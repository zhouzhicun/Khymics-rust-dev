# 用本地 xdec 核对 ARM64 解码和 SIMD 移位

这是可选测试，正常构建和导出只需 Rust。测试还需要本机的 xdec 源码、支持 C++20 和 `std::format` 的 clang++、GNU make、Bash 和 Python 3。测试无需 .NET 或 Capstone。工具通过公开的 SpecEngine 和 IL 解释器接口调用本地 xdec，仓库中不含 xdec 实现或生成的规则表。

从 Khymics Rust 项目根目录运行以下命令。第二个参数选用独立输出目录。重复运行会更新其中的报告并复用已编译的目标文件，更换源码目录或工具链时请用新目录。

```sh
tools/xdec-check/run.sh ../xdec-master ../test/khymics-rust/xdec
```

## 机器字采样

`sample.py` 读取 `specs/arm64.xspec` 及其包含的文件。它为每条编码规则组合 6 个固定字段样本和默认 128 个可复现随机样本，再加 7 个捕获的移位机器字，去重后按照机器字排序。解码地址固定为 `0x10000000`。约束、优先级、别名和具体语义由 xdec 自己判定。附加参数 `--samples N` 调整每条规则的随机样本数，`--words 文件` 增加每行一个八位十六进制的机器字。

* `specs.csv` 列出规格文件的 SHA-256 摘要。`rules.csv` 列出实际命中数，包括未命中的规则。
* `words.csv` 保存 xdec 的规则、状态和反汇编。`result.csv` 在此基础上提供 Rust 解码结果，`words.log` 汇总两端分类。
* xdec 的 `lifted` 表示产生普通 IL 操作。`intrinsic` 和 `unmodelled` 分别表示存在内建操作或未建模操作。Rust 的 `classified` 表示识别操作类别，`decoded` 表示只解码，`simd_shift` 表示可用的动态移位语义。`invalid` 可能来自保留编码或未支持的指令。两端分类不能衡量最终 C# 的语义正确率。
* 旧 Khymics `words.csv` 的 `mnemonic` 和 `assembly` 分别读为 `capstone` 和 `xdec_asm`。本工具独立生成的数据保留空的 `capstone` 列。

## 逐例解释执行

`reference.cpp` 让 xdec 处理 USHL、SSHL 的 14 种向量布局和两种 D 标量布局。每种布局只提升一次，随后变换寄存器输入。目标寄存器与控制寄存器都是 q20，数据来自 q17。每个通道覆盖低字节的全部 256 种取值，包含 −128、零和超过通道位宽的左右移。每组控制量配四个不同数据向量。

`simd.tsv` 保存 xdec 的原始输入和输出。`simd.csv` 记录 Rust 从同一机器字解码出的操作的完整 128 位结果以及逐例判定。`simd.log` 给出实际执行的布局和通道总数。未生成普通 IL 的布局记为 `skipped`，没有参加数值对照。七种 USHL 向量布局缺失、样本不全、解释执行异常或结果不一致都会导致失败。包含 SSHL 的独立参考可用 [zword 对照工具](../zword-check/run.sh)。

已有输出时，可以单独重跑 Rust 端。

```sh
out=../test/khymics-rust/xdec
cargo run --release --locked --bin arm64-check -- "$out/words.csv" "$out/result.csv"
cargo run --release --locked --bin arm64-check -- --simd "$out/simd.tsv" "$out/simd.csv"
```

本工具的构建脚本、C++ 接口和采样方法改编自 Khymics 原仓库自有的 `tests/XdecArm64`。构建生成的 xdec 参考可执行文件留在本地输出目录，请遵循所用外部项目的许可。
