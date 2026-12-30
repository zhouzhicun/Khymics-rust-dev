"""Generate words.csv from a local xdec checkout and the actual spec engine.

Sampling and TSV validation adapted from Khymics/tests/XdecArm64/compare.py.
Only the fixed encoding bits guide sampling. The engine evaluates all guards.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import random
import re
import subprocess


def rules(path, seen):
    """Read fixed encoding bits only. xdec itself resolves predicates, priorities and aliases."""
    if path in seen:
        return
    seen.add(path)
    text = re.sub(r'//[^\n]*', '', path.read_text())
    for include in re.findall(r'^\s*include\s+"([^"]+)"', text, re.M):
        yield from rules((path.parent / include).resolve(), seen)
    starts = list(re.finditer(r'^\s*insn\s+(\w+)\s*\{', text, re.M))
    for index, start in enumerate(starts):
        end = starts[index+1].start() if index+1 < len(starts) else len(text)
        encoding = re.search(r'^\s*encoding\s+(.+)$', text[start.end():end], re.M)
        if not encoding:
            raise ValueError('Missing encoding for ' + start[1])
        value = mask = size = 0
        for token in encoding[1].split():
            if re.fullmatch(r'"[01]+"', token):
                width, bits = len(token)-2, int(token[1:-1], 2)
                fixed = (1 << width) - 1
            elif re.fullmatch(r'\w+:\d+', token):
                width, bits, fixed = int(token.split(':')[1]), 0, 0
            else:
                raise ValueError('Unexpected encoding field ' + token)
            size += width
            value = value << width | bits
            mask = mask << width | fixed
        if size != 32:
            raise ValueError('Non-32-bit rule ' + start[1])
        yield start[1], path.stem, value, 0xffffffff ^ mask


def samples(definitions, count):
    # Cover zero and all-ones fields, register aliases, and other combinations.
    for name, _, value, variable in definitions:
        generator = random.Random(name)
        fields = [0, 0xffffffff, 0x55555555, 0xaaaaaaaa, 0x00010021, 0x00420020]
        fields.extend(generator.getrandbits(32) for _ in range(count))
        for field in fields:
            yield f'{value | field & variable:08x}'


def run(command, words, columns):
    result = subprocess.run(command, input=''.join(w + '\n' for w in words),
                            stdout=subprocess.PIPE, text=True, check=True)
    rows = [line.split('\t') for line in result.stdout.splitlines()]
    if len(rows) != len(words) or any(len(row) != columns or row[0].lower() != word
                                         for row, word in zip(rows, words)):
        raise ValueError(f'Invalid TSV or word ordering from {command[0]}')
    return rows


def write(path, header, rows):
    with path.open('w', encoding='utf-8', newline='') as stream:
        writer = csv.writer(stream)
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('xdec', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--samples', type=int, default=128, help='Extra random words per rule')
    parser.add_argument('--words', type=Path, help='Additional words, one 8-digit hex code per line')
    args = parser.parse_args()
    if args.samples < 0:
        parser.error('Negative sample count')
    spec = (args.xdec / 'specs/arm64.xspec').resolve()
    files = set()
    definitions = list(rules(spec, files))
    groups = {name: group for name, group, *_ in definitions}
    if not groups or len(groups) != len(definitions):
        raise ValueError('Missing rules or duplicate names')
    words = set(samples(definitions, args.samples))
    # The same additional register-overlap examples as the Khymics word set.
    words.update('2ea14400 2ea24402 2ea24421 2eaa4400 2ead4400 2eaf4400 6eb44634'.split())
    if args.words:
        for line in args.words.read_text().splitlines():
            if not re.fullmatch('[0-9a-fA-F]{8}', line.strip()):
                parser.error('Expected one 32-bit instruction per line')
            words.add(line.strip().lower())
    output = args.output.resolve()
    rows = run([str(output / 'build/reference'), str(spec)], sorted(words), 4)
    matches = Counter(row[1] for row in rows)
    if any(r[1] not in groups and r[1] != '-' for r in rows):
        raise ValueError('Unknown reference rule')
    write(output / 'specs.csv', ['file', 'sha256'],
          ((p.relative_to(spec.parent), sha256(p.read_bytes()).hexdigest()) for p in sorted(files)))
    write(output / 'words.csv', ['word', 'group', 'rule', 'xdec', 'xdec_asm'],
          ((w, groups.get(rule, '-'), rule, status, asm) for w, rule, status, asm in rows))
    write(output / 'rules.csv', ['group', 'rule', 'matched'],
          ((group, rule, matches[rule]) for rule, group in sorted(groups.items())))
    missed = sorted(groups.keys() - matches.keys())
    print('Sampled', len(words), 'words, matched', len(groups)-len(missed), 'of', len(groups), 'rules.')
    if missed:
        print('Unmatched rules:', ', '.join(missed))
    if any(r[2] == 'failed' for r in rows):
        raise ValueError('xdec failed to elaborate one or more instructions')


if __name__ == '__main__':
    main()
