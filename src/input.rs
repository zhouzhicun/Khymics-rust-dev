//! Resolve the two IL2CPP inputs once, including Android split packages.
use anyhow::{Context, Result, bail, ensure};
use std::io::{Cursor, Read, Seek};
use std::path::Path;
use zip::ZipArchive;

const MAX_MEMBER: u64 = 2 << 30;

#[derive(Default)]
pub struct Inputs {
    pub elf: Vec<u8>,
    pub metadata: Vec<u8>,
}
impl Inputs {
    pub fn open(path: &Path, metadata: Option<&Path>) -> Result<Self> {
        let mut pair = Self::default();
        if let Some(meta) = metadata {
            pair.elf = std::fs::read(path).with_context(|| path.display().to_string())?;
            pair.metadata = std::fs::read(meta).with_context(|| meta.display().to_string())?;
        } else if path.is_dir() {
            pair.directory(path, 0)?;
        } else if is_archive(path) {
            pair.archive(std::fs::File::open(path)?, 0)?;
        } else {
            bail!(
                "provide both libil2cpp.so and global-metadata.dat, an Android archive or a directory"
            )
        }
        ensure!(!pair.elf.is_empty(), "no arm64-v8a/libil2cpp.so found");
        ensure!(!pair.metadata.is_empty(), "no global-metadata.dat found");
        Ok(pair)
    }

    fn directory(&mut self, dir: &Path, depth: usize) -> Result<()> {
        ensure!(depth < 32, "directory nesting limit exceeded");
        let mut files = std::fs::read_dir(dir)?.collect::<std::io::Result<Vec<_>>>()?;
        files.sort_by_key(|e| e.file_name());
        for file in files {
            let kind = file.file_type()?;
            let path = file.path();
            if kind.is_dir() {
                self.directory(&path, depth + 1)?;
            } else if kind.is_file() {
                let name = path.to_string_lossy();
                if name.ends_with("/libil2cpp.so") && (depth == 0 || name.contains("/arm64-v8a/")) {
                    Self::put(&mut self.elf, std::fs::read(path)?, "arm64 library")?;
                } else if name.ends_with("/global-metadata.dat") {
                    Self::put(&mut self.metadata, std::fs::read(path)?, "metadata")?;
                } else if depth == 0 && is_archive(&path) {
                    self.archive(std::fs::File::open(path)?, 0)?;
                }
            }
        }
        Ok(())
    }

    fn put(slot: &mut Vec<u8>, data: Vec<u8>, what: &str) -> Result<()> {
        ensure!(
            slot.is_empty() || *slot == data,
            "ambiguous {what}, provide an explicit input pair"
        );
        *slot = data;
        Ok(())
    }

    fn archive(&mut self, reader: impl Read + Seek, depth: usize) -> Result<()> {
        let mut zip = ZipArchive::new(reader)?;
        for i in 0..zip.len() {
            let mut file = zip.by_index(i)?;
            let name = file.name().to_owned();
            let nested = depth == 0 && name.ends_with(".apk");
            let elf = name.ends_with("arm64-v8a/libil2cpp.so") || name == "libil2cpp.so";
            let meta = name.ends_with("/global-metadata.dat") || name == "global-metadata.dat";
            if !nested && !elf && !meta {
                continue;
            }
            // Read selected entries in memory. Archive names never become filesystem paths.
            ensure!(file.size() <= MAX_MEMBER, "oversized archive entry {name}");
            let mut data = Vec::new();
            (&mut file).take(MAX_MEMBER + 1).read_to_end(&mut data)?;
            ensure!(
                data.len() as u64 <= MAX_MEMBER,
                "oversized archive entry {name}"
            );
            if nested {
                self.archive(Cursor::new(data), depth + 1)?
            } else if elf {
                Self::put(&mut self.elf, data, "arm64 library")?
            } else {
                Self::put(&mut self.metadata, data, "metadata")?
            }
        }
        Ok(())
    }
}
pub fn is_archive(path: &Path) -> bool {
    matches!(
        path.extension().and_then(|e| e.to_str()),
        Some("apk" | "xapk" | "apks" | "aab" | "zip")
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn archive(name: &str, data: &[u8]) -> Vec<u8> {
        let mut w = zip::ZipWriter::new(Cursor::new(Vec::new()));
        w.start_file(name, zip::write::SimpleFileOptions::default())
            .unwrap();
        w.write_all(data).unwrap();
        w.finish().unwrap().into_inner()
    }
    #[test]
    fn split_packages_are_joined_without_writing_member_paths() {
        let mut data = Inputs::default();
        let elf = archive("lib/arm64-v8a/libil2cpp.so", b"ELF");
        let meta = archive(
            "assets/bin/Data/Managed/Metadata/global-metadata.dat",
            b"MD",
        );
        for apk in [archive("base.apk", &meta), archive("split.apk", &elf)] {
            data.archive(Cursor::new(apk), 0).unwrap();
        }
        assert_eq!(data.elf, b"ELF");
        assert_eq!(data.metadata, b"MD");
        let second = archive("lib/arm64-v8a/libil2cpp.so", b"OTHER");
        assert!(data.archive(Cursor::new(second), 0).is_err());
        assert_eq!(data.elf, b"ELF");
    }
}
