# Khymics Rust

面向 Android ARM64 的 Unity IL2CPP 命令行还原工具。输入为未加密的 ELF64 和匹配的 global-metadata.dat，也可以直接读取 APK、XAPK、APKS、AAB 或拆包目录。Rust 程序独立运行，不依赖桌面界面、.NET、Capstone 或外部反编译器。

**迁移状态**　本版本能够定位入口、构建 SSA 并导出 C# 风格的伪代码。输出中的 Native 调用、dynamic 临时量和标签用于保留机器级行为。尚未完成原版的完整类型推断、异常与间接跳转恢复、复杂循环和迭代器重建、项目生成及编译验证。不能把产物直接作为可编译的 Unity 项目。

## 构建与运行

需要支持 Rust 2024 的工具链，开发环境使用 rustc 1.101。使用 rustup 时可先执行下列命令加载工具链。

~~~sh
source "$HOME/.cargo/env"
cargo build --release --locked
cargo test --release --locked
cargo clippy --all-targets --locked -- -D warnings
cargo fmt --check
bin=./target/release/khymics
"$bin" --help
~~~

以下示例假定 input 目录里有一对匹配的文件。单方法的地址、token 与索引取自具体构建。token 在不同程序集中会重复。

~~~sh
"$bin" inspect input --images
"$bin" inspect game.xapk
"$bin" native-decompile input index:12366 out/method.cs --ssa out/method.ssa
"$bin" native-decompile input/libil2cpp.so input/global-metadata.dat none \
    token:0x060004C8 out/by-token.cs Unscrewed.MiniGames.dll
"$bin" export input out/user all auto --strict -j 6
"$bin" export game.apk out/selected Assembly-CSharp.dll auto PlayerController,GameManager
"$bin" export input/libil2cpp.so input/global-metadata.dat out/assemblies \
    Assembly-CSharp.dll,Game.dll none skip:UnusedType
~~~

- 单方法也可用 ELF 虚拟地址，如 0x77c7c1c。不同定义共享入口时请指定索引或程序集和 token。指定文件必须尚未存在，批量输出目录须为空。
- 默认自动选择用户程序集。all 选取全部符合原项目用户程序集名称规则的程序集，包括小程序集。可单独指定框架程序集。类型过滤支持名称列表、skip 前缀与根类型数量上限，嵌套类型单独输出。
- 支持 auto 和 none 两个兼容参数。自定义 profile、项目和桩 DLL 生成尚未迁移。默认每个方法最多 262144 条指令，可通过 --max-instructions 设置。-j 控制并行度，大方法串行进入还原阶段。
- manifest.csv 给出逐方法地址、诊断、耗时和源码路径。coverage.csv 与 coverage.md 汇总整个导出。partial 表示有 Native 引用、未解析操作、未绑定调用或无效机器字。emitted 只表示输出成功。--strict 在方法失败或超过上限时返回非零，仍允许 partial 和没有入口的方法。
- 真实样本已验证元数据版本 31 和 39。24 到 39 的合成表有布局测试，不保证覆盖所有 Unity 构建变体。目标平台限小端 AArch64，缺少可信方法边界或注册表会报告错误。

## 实现

1. [输入](src/input.rs)、[元数据](src/metadata.rs) 和 [ELF](src/native.rs) 读取各自的索引空间。按程序集和 token 查直接方法表，按 MethodSpec 与 GenericMethodFunctions 找共享泛型实现。优先使用异常展开表边界，并限制在下一已知入口之前。
2. [ARM64 前端](src/arm64.rs) 使用 yaxpeax-arm 读取原始编码。Rust 层处理别名、条件码、位域、访存、寄存器副作用、控制流和 SIMD 移位。借鉴 xdec 分离输入与写回的语义和 zword 对向量宽度、通道及符号的显式建模。两者源码只供可选对照工具使用。普通指令的语义覆盖仍不完整。
3. [控制流与 SSA](src/graph.rs) 用工作队列求可达块和活跃寄存器。直接调用查元数据索引，间接调用核对接收者、槽位、函数指针和隐藏的 MethodInfo 参数。[运行时函数](src/helpers.rs) 的识别结合符号、重定位、调用链与指令语义。只在确认调用不会返回时截断后继。可用 --keep-fallthrough 单独诊断截断对覆盖量的影响，该模式会包含异常调用后可能无法执行的指令。
4. [类型传播](src/infer.rs) 参考 xdec 的类型传递和 zword 的虚调用分析。用 SSA 定义区分对象、类指针和静态字段区，在合流处丢弃冲突信息。对可验证的 [泛型实例](src/specialize.rs) 用实际类型计算 AAPCS64 参数和返回寄存器。浮点聚合值各部分来源、顺序和类型一致时才重组。
5. [栈分析](src/stack/plan.rs) 验证栈槽的覆盖范围、逃逸、所有前驱上的写入、调用影响和保存恢复配对。[访存还原](src/usage.rs) 区分外部指针、元数据槽及槽值。字段访问要求偏移、宽度和寄存器类型相容。常量折叠要求内存只读且不受重定位影响。
6. [生成器](src/emit.rs) 只合并同一块内可证明连续的对象分配和对应构造调用。确认[元数据初始化保护块](src/guard.rs)没有其他效果或逃逸值时，伪代码保留初始化注释。--ssa 仍保留原始初始化路径。
7. [结构化](src/structure.rs) 在验证区域入口和出口后生成条件、循环、break 和 continue。沿原控制流边执行并行赋值。不能证明等价时保留 goto 和显式机器操作。

### 绑定与布局的判定条件

- 前索引访存按调整后的地址访问，后索引按原地址访问，两者分别把新基址写入独立的 SSA 值。基址与数据寄存器重叠时停止字段推断。只有实际托管引用字段赋值和已知[写屏障](src/emit/barrier.rs)指向同一槽、期间无其他副作用且调用输出没有活跃用途时，才由赋值表达屏障语义。
- 对不含字段的值类型，只有每条入口路径都能证明隐式接收者没有被读取时，才允许重建[被省略的接收者](src/emit/receiver.rs)。检查限于短方法的前 64 条指令，遇到未知指令、回边或接收者被覆盖前的调用就退出。不会递归反编译被调方法。
- [接口分派](src/infer/indirect.rs)核对接口偏移、槽位、方法地址和隐藏参数的 SSA 来源，覆盖直接命中与运行时查找汇合的情况。[委托调用](src/infer/delegate.rs)要求分派入口、目标参数和方法信息来自同一个委托，并校验 Invoke 的寄存器布局。若有其他消费者，保留查表读取。
- [泛型布局](src/layout.rs)按实际类型参数替换字段类型，分别处理装箱偏移与内联大小，核对对齐、注册尺寸和嵌套实例。缓存按实例区分，遇到自引用、缺少类型或不支持的布局就停止推导。
- [跨字段读写](src/emit/packed.rs)先确定[完整字节区间](src/infer/span.rs)。只对连续且无重叠的字段拆分常量写入。读取按小端顺序合并位模式，再按指令符号和目标寄存器宽度扩展。填充、显式重叠和不确定值保留原始访存。拆分的赋值描述各字段的结果，不保证并发访问的原子性。
- [相对跳转表](src/graph/switch.rs)要求无符号范围检查、已验证的索引和步长、只读表数据及方法内的有效目标。可在范围分支之前回查最多 16 条指令，要求比较结果及受检索引保持不变。分派块中的寄存器复制会追溯到受检值，使用 64 位索引时单独验证高位。穿插的普通读写及仍有消费者的表项保持在原顺序。
- 验证后的目标参与可达性分析、SSA 和结构化。越界路径保留原分支，相同目标只执行一组并行赋值。发现绕过检查的额外入口时放弃这张表。跳转表会让更多指令进入输出，比较占位数时应同时比较指令数和跳过的字数。可用 `--no-jump-tables` 单独关闭这一步。

### 接口查找、栈帧和向量常量

- [运行时探测](src/helpers/interface.rs)从已确认的接口辅助函数中测量接口数量字段，交叉核对表基址、元素步长和循环回边。缺少证据或多个实现不一致时保留原查找。
- [接口查找折叠](src/infer/lookup.rs)验证接收者、接口元数据、方法槽位、闭合签名、查找两侧的地址计算及目标与 MethodInfo 的私有使用。查找结果被其他代码使用时保留控制流。仅在[生成视图](src/structure.rs)重连边并更新合流赋值的前驱，原始 SSA、指令和基本块统计保持不变。
- 静态引用字段赋值只有在地址相同且没有其他可见作用时才吸收对应的写屏障。栈地址被复制到局部槽位时，要求槽位无读者、无别名重叠、无外部逃逸，才移除独立的寄存器保存和恢复。不可返回分支上的单独 LR 保存也需证明没有读者。
- [ARM64 向量立即数](src/arm64/semantics.rs)按编码展开每个通道，区分 MOVI、MVNI 全写与 BIC、ORR 对目标旧值的读改写。窄向量写入清空高 64 位。未知输入保留显式操作。
- [重定位索引](src/native/reloc.rs)对密集且已对齐的地址使用位图和前缀计数，稀疏、重复或未对齐的表仍走二分查找。Rust 库的 `Model.address_map` 值类型变为 `AddressMethods`，单一方法无需单独分配，使用 `as_slice()` 可读取全部方法。命令行接口保持不变。

### 抽象方法、引用参数和浮点聚合

- [虚调用绑定](src/infer/abstract_slots.rs)检查接收者、类指针、槽位、同一内存版本上的函数指针和配对的 MethodInfo。对于已支持版本的抽象类，无效槽标记可以沿同样缺项且没有本地声明的基类链回溯，直到找到唯一的抽象声明。普通继承槽要求每层登记的令牌一致。不会推断具体子类。返回类型可以解开后续调用，最多迭代 8 次。
- [类型注册表](src/native/registration.rs)从最多 256 条普通值类型记录判断引用标志位的位置，跳过两种布局中可能为引用的记录。[闭合泛型签名](src/specialize.rs)分别核对类型参数和方法参数的所有者与序号。引用参数使用整数寄存器，结构体的字段解析使用未装箱的偏移。
- [参数生成](src/emit.rs)对已知的引用类型签名保留原参数的 `ref` 或 `out`。只有实际地址、元素类型和宽度匹配时才直接传递字段或数组元素。无法证明可写位置时，`Native.ByRef<T>(address)` 表示原地址的引用，仍需进一步还原。未闭合的参数保留原始地址表达式。
- 完整向量复制会保留源值的标量或向量属性。对同构浮点聚合，只有所有成员均公开、同宽、名称唯一、布局连续且总尺寸吻合时才生成字段访问。嵌套、填充和显式重叠布局继续保留按位置提取。

### 泛型调用与字段布局

- [泛型调用绑定](src/infer/generic.rs)要求快速路径的表项偏移来自同一个接收者、同一个接口的相等分支。慢速路径、解析函数和隐藏参数须指向一致的元数据。目标寄存器与实参重叠时不合并。[查表折叠](src/infer/lookup/generic.rs)还会检查内存版本、对外可见的副作用和所有被移除值的使用者。绑定成功后仍可保留未能证明等价的查表步骤。
- [方法特化](src/specialize.rs)保留枚举的托管名称，按已验证的底层整型分配寄存器。数组和构造引用的实参必须闭合。[布局计算](src/layout/closed.rs)把字段的存储大小与可输出的类型名分开。缺少封闭类型索引时，可以用已证明的大小和对齐量定位后续字段，不能据此给原字段命名。遇到未确定宽度的值类型或不一致的注册偏移时停止推导。
- [数组游标](src/emit/cursors.rs)仅在首元素地址、步长、同步索引、边界检查和引用形参都匹配的循环里生成数组元素访问。保留原来的检查顺序。开放泛型类的引用传参还需要[验证前导字段的固定宽度](src/layout/invariant.rs)。
- [常量传播](src/fold.rs)保留只读段加载和向量浮点立即数的原始位。跨字段存储按已知布局分解，各字段分别解释自己的位段。生成表达式时单独处理一条指令多次读取同一寄存器的情形，避免重复展开，保持 SSA 使用关系不变。

这些检查参考了 xdec 的调用点事实与已知位分析、zword 的间接转移与存储区间分析，以及 C# Khymics 的泛型上下文绑定、接口查找和跨字段存储处理。Rust 实现直接使用当前方法的 SSA、IL2CPP 元数据和目标文件的只读映射。

### 运行时泛型上下文、栈引用和跳转表

- [运行时泛型上下文](src/native/registration/context.rs)按所属程序集和类型令牌查询 ARM64 模块中以指针存放的 RGCTX 表。只接纳经验证的类槽位。调用点还需确定 MethodSpec 的声明类和实参，且每次初始化前后的两个候选值均能追溯至同一类。缺少闭合接口的类型索引时，使用声明和各个已解析的实参验证签名，不把开放类型当作已闭合的结果。
- [结构体传参](src/layout.rs)依据完整字段布局识别占用单个通用寄存器的结构体，排除同构浮点聚合和无法证明的重叠。单寄存器的打包返回目前只放行已验证的单字段形式。
- [栈局部变量](src/stack/plan/borrow.rs)可为已确认类型的托管引用保留同一个可写位置。检查对齐、宽度、别名、指针外逸、参数窗口和各条路径上的确定赋值。调用返回后读取该变量时保留调用产生的新值。无法证明时保留原地址表达式。
- [跳转表](src/graph/switch.rs)支持从条件分支目标或顺序流进入分派块。跨基本块的索引零扩展和提前计算的表基址都在补全后继后重新验证。若表位于可执行段，额外要求 ELF 节头证明整张表是不可执行、只读、无重定位覆盖的数据，且节与段的文件偏移一致。普通常量读取的权限判断保持不变。

### 双寄存器值和调用边界

- [AAPCS64 参数分配](src/model.rs)对布局已验证、大小为 9 至 16 字节且不属于同构浮点聚合体的结构体使用两个连续的通用寄存器。要求有整数、枚举或引用字段作为依据。非泛型值需核对已注册的大小与偏移，闭合泛型需验证顺序布局。两个寄存器放不下时，后续整数参数也转入栈传递。间接调用还要给 MethodInfo 留出位置。
- [双字跟踪](src/emit/pair.rs)借鉴 zword 对第二个返回值的区分和 xdec 的调用前后寄存器模型，分别保留低位和高位的 SSA 来源。只有顺序、有效字节和实际类型一致才会重用整个结构体。跨字段读写要求覆盖精确，无法确认的拆分和重组分别保留为 `Native.StructWord` 和 `Native.FromWords`，计入 opaque。可写的整数结构体还支持[按字段还原](src/emit/pair/record.rs)。
- [直接泛型调用](src/infer/direct_results.rs)需要局部 MethodInfo 指向目标方法的 MethodSpec。实参分配不变时可以单独恢复双字返回。仅在前面参数分配不变且最后一个参数双字同源时，才为开放签名补入高位。私有引用字段只有在能确认公开访问路径时才输出成员读取。简单访问器仅检查精确的加载和返回两条指令。
- [栈槽识别](src/stack/plan.rs)区分临时 X8 和隐藏的返回缓冲区。分派块重新加载栈上索引时，[跳转表恢复](src/graph/switch.rs)要求每条到达路径都能追溯到相同寄存器、宽度和偏移的写入。控制流图补齐后重新核验全部前驱。

### 结构体合流、构造和数组区间

- [合流处理](src/emit/pair/merge.rs)在返回处逐条核对前驱。两个只供返回使用的 φ 值必须来自同一个结构体的有序双字，或同时为零。各分支的赋值沿用并行复制逻辑。
- [构造函数检查](src/emit/pair/constructor.rs)只读取有界的叶函数指令。每个参数必须精确写入对应字段，且覆盖宽度、偏移和类型匹配。[布尔字段](src/emit/pair/flags.rs)还需证明存储字节中除最低位外均为零。若成对存储的目标未知，只有完整且有序的 16 字节值才输出一条 `Native.StorePair64(基址, 字节偏移, 值)`，计为一次未解析访存。
- [静态泛型调用](src/infer/direct_results.rs)从隐藏参数中的 MethodSpec 核实闭合声明类型、数组元素和实际结果布局。[数组区间](src/emit/pair/interval.rs)要求空数组引用分支、非空分支的两次无符号检查、元素步长及所有合流来源相符。恢复出的 Span 保留原数组与偏移，异常调用仍按原控制流执行。

### 条件、接口调用与构造函数

- [条件恢复](src/emit/condition.rs)按 SSA 定义区分加法、减法、位测试与浮点比较。模型参考 xdec 的 NZCV 真值表和 zword 的带宽度运算结果。浮点比较区分有序和无序结果。条件比较未执行时，按消费指令的条件码判断 NZCV 立即数。只有所有消费者都使用相同或相反的判定，才把标志位替换为共享布尔值。
- [指令解码](src/arm64.rs)从 64 位扩展加减指令的编码区分 UXTW 和普通左移。扩展发生在移位之前。整数比较按照操作宽度解释有符号值，显式处理布尔形参和返回值。
- [接口槽地址](src/usage.rs)允许跨多个 φ 节点回查。所有外部来源都必须指向同一份已核验的类型元数据，每个循环都要有外部来源。[实际分派](src/infer/indirect.rs)仍需通过接收者、槽位、隐藏参数和签名校验。
- [无参基类构造](src/emit/constructors.rs)要求入口处的原始接收者、直接父类和唯一调用目标，并排除先行可见写入。分配后直接调用父类构造器时，只有派生类的无参构造器被证明只转发到该目标才合并。装箱读取未知长度时，[栈帧分析](src/stack/plan.rs)保留从复制源起的整个范围，只消除独立且不会被观察到的保存与恢复。

## 可复现检查

可选的 [标量执行检查](tools/scalar-check/run.sh)需要 .NET 10 SDK 和已缓存的 Rust 依赖。脚本从合成 ELF 输入生成 12 个算术方法和 224 个条件判断方法，直接编译并执行输出。以 BigInteger 和独立的条件码真值表核对长乘法、累加减、寄存器右移、整数与浮点比较、位测试、条件比较和扩展移位。该检查不需要游戏样本。

回归输入可以是一个目录，也可以是若干包子目录。每个包内放置 libil2cpp.so、global-metadata.dat 和无表头的 targets.tsv。五列以制表符分隔，依次为方法索引、入口虚拟地址、token、程序集文件名、方法名。每条记录先核对这五项，任何不匹配都记入报告并使最终退出码非零。

~~~sh
"$bin" regress cases out/regression -j 6
python3 tools/check-output.py out/regression
python3 tools/compare-output.py out/previous out/regression --native
"$bin" regress cases out/diagnostic -j 6 --keep-fallthrough
"$bin" --no-jump-tables regress cases out/without-tables -j 6
tools/xdec-check/run.sh /path/to/xdec-master out/xdec
tools/zword-check/run.sh /path/to/zword
tools/scalar-check/run.sh
~~~

回归命令在同一个线程池中最多同时分析两个包。只有两个输入文件对的总大小不超过 384 MiB 且至少有两个线程时才会并行，同一时刻只允许一个超过大方法阈值的任务。

[对比脚本](tools/compare-output.py) 支持两份 export 或两份 regress 结果，校验身份、统计状态变更并报告逐方法指标增减。same_counts 表示指令数、块数、边数及跳过的字数相同，并不能证明路径或语义等价。--native 另按源文件去重，排除注释、字符串及名称末尾包含 Native 的其他类型。清单中的 native_references 延用旧版子串计数以便比较。

检查脚本核对标签、临时量声明和统计信息，不执行导出的代码。参见 [xdec 对照说明](tools/xdec-check/README.md) 与 [zword 检查程序](tools/zword-check/check.rs)。机器字分类、数值对照、方法写出和语义正确率是不同指标。

本项目从 Khymics-dev 的 f3f24c4 开始迁移，沿用 [GPLv3](LICENSE)。第三方 Rust 依赖版本见 Cargo.lock。可选测试使用另行提供的 xdec 和 zword 源码，仓库不含游戏输入或导出物。
