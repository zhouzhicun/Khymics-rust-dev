// Adapter derived from Khymics/tests/XdecArm64/reference.cpp.
// Optional test executable. The spec and its interpreter come from a local xdec checkout.
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <format>
#include <iostream>
#include <string>
#include <string_view>
#include <system_error>

#include "xdec/il/interp.h"
#include "xdec/spec/engine.h"

namespace {
namespace il = xdec::il;
namespace spec = xdec::spec;
constexpr uint64_t pc = 0x10000000;

spec::DecodedInsn decode(const spec::SpecEngine& engine, uint32_t word) {
    std::array<std::byte, 4> bytes{};
    for (unsigned i = 0; i < bytes.size(); ++i)
        bytes[i] = static_cast<std::byte>((word >> (8 * i)) & 0xffu);
    return engine.decode(bytes, pc);
}

std::string_view lift(const spec::SpecEngine& engine, const spec::DecodedInsn& insn, il::Function& fn) {
    const auto block = fn.createBlock(pc);
    fn.setEntryBlock(block);
    // Provide destination blocks for direct branches without following them.
    spec::LiftSite site{&fn, block, pc, [&fn](uint64_t address) {
        const auto target = fn.blockAt(address);
        return target.valid() ? target : fn.createBlock(address);
    }};
    auto result = engine.elaborate(insn, site);
    if (!result) {
        std::cerr << engine.program().instructions[insn.instruction].name << " " << result.error().format() << '\n';
        return "failed";
    }
    bool intrinsic = false;
    for (auto id : fn.block(block).ops) {
        const auto code = fn.op(id).code;
        if (code == il::OpCode::Unimplemented) return "unmodelled";
        if (code == il::OpCode::Intrinsic || code == il::OpCode::PureIntrinsic) intrinsic = true;
    }
    // A valid no-op may legitimately produce an empty block.
    return intrinsic ? "intrinsic" : "lifted";
}

std::string escape(std::string_view value) {
    std::string text;
    for (char c : value) {
        switch (c) {
            case '\\': text += "\\\\"; break;
            case '\t': text += "\\t"; break;
            case '\n': text += "\\n"; break;
            case '\r': text += "\\r"; break;
            default: text += c;
        }
    }
    return text;
}

int batch(const spec::SpecEngine& engine) {
    const auto& program = engine.program();
    std::string line;
    size_t number = 0;
    while (std::getline(std::cin, line)) {
        ++number;
        if (!line.empty() && line.back() == '\r') line.pop_back();
        uint32_t word = 0;
        const char* end = line.data() + line.size();
        const auto parsed = std::from_chars(line.data(), end, word, 16);
        if (line.size() != 8 || parsed.ec != std::errc{} || parsed.ptr != end) {
            std::cerr << "Expected eight hexadecimal digits on line " << number << '\n';
            return 2;
        }
        const auto insn = decode(engine, word);
        if (!insn.valid) {
            std::cout << line << "\t-\tinvalid\t-\n";
            continue;
        }
        il::Function fn(program.arch, program.registers, pc);
        const auto status = lift(engine, insn, fn);
        std::cout << line << '\t' << program.instructions[insn.instruction].name << '\t'
                  << status << '\t' << escape(engine.disassemble(insn)) << '\n';
    }
    std::cout.flush();
    return std::cin.bad() || !std::cout ? 1 : 0;
}

// Rd and Rm intentionally overlap. The same lifted block executes repeatedly
// with different old destinations, making the direction and count dynamic.
int simd(const spec::SpecEngine& engine) {
    const auto& program = engine.program();
    const auto dataReg = program.registers.find("q17");
    const auto countReg = program.registers.find("q20");
    if (!dataReg.valid() || !countReg.valid()) return 1;
    constexpr std::array<il::ConcreteValue, 4> data = {{
        {0, 0},
        {~uint64_t{}, ~uint64_t{}},
        {0x7f00810312345678ULL, 0x80000001ff011000ULL},
        {0x8000000000000001ULL, 0x01234567abcdef01ULL},
    }};
    std::cout << "word\tstatus\trule\twidth\tlanes\tseed\tdata\tcontrol\tresult\n";
    for (bool isUnsigned : {true, false}) {
        for (unsigned layout = 0; layout < 8; ++layout) {
            const bool scalar = layout == 7;
            const bool wide = layout >= 3;
            const uint32_t size = scalar ? 3 : (wide ? layout - 3 : layout);
            const unsigned width = 8u << size;
            const unsigned lanes = scalar ? 1 : (wide ? 128 : 64) / width;
            const uint32_t word = 0x0e344634u | (size << 22) | (uint32_t{wide} << 30)
                                  | (uint32_t{isUnsigned} << 29) | (uint32_t{scalar} << 28);
            const auto insn = decode(engine, word);
            il::Function fn(program.arch, program.registers, pc);
            const auto status = insn.valid ? lift(engine, insn, fn) : std::string_view{"invalid"};
            const auto prefix = std::format("{:08x}\t{}\t{}\t{}\t{}\t", word, status,
                insn.valid ? program.instructions[insn.instruction].name : "-", width, lanes);
            if (status != "lifted") {
                std::cout << prefix << "-\t-\t-\t-\n";
                if (status == "failed") return 1;
                continue;
            }
            fn.appendReturn(fn.entryBlock(), insn.next());
            for (unsigned seed = 0; seed < 256; ++seed) {
                il::ConcreteValue ctrl{0xaabbccddeeff1122ULL, 0x9988776655443322ULL};
                for (unsigned i = 0; i < lanes; ++i) {
                    const unsigned start = i * width;
                    auto& part = start < 64 ? ctrl.lo : ctrl.hi;
                    const unsigned shift = start % 64;
                    const uint64_t byte = (seed + 43 * i) & 255;
                    part = (part & ~(uint64_t{255} << shift)) | (byte << shift);
                }
                for (const auto input : data) {
                    il::Interpreter interp(fn);
                    interp.writeRegister(dataReg, input);
                    interp.writeRegister(countReg, ctrl);
                    const auto stop = interp.runBlock(fn.entryBlock());
                    if (stop.stop != il::ExecStop::Return || interp.readRegister(dataReg) != input) {
                        std::cerr << prefix << "unexpected execution stop or source mutation\n";
                        return 1;
                    }
                    const auto output = interp.readRegister(countReg);
                    std::cout << prefix << std::format("{}\t{:016x}{:016x}\t{:016x}{:016x}\t{:016x}{:016x}\n",
                        seed, input.hi, input.lo, ctrl.hi, ctrl.lo, output.hi, output.lo);
                }
            }
        }
    }
    std::cout.flush();
    return !std::cout;
}
} // namespace

int main(int argc, char** argv) {
    const bool execute = argc == 3 && std::string_view(argv[2]) == "--simd";
    if (argc != 2 && !execute) {
        std::cerr << "Usage: reference <specs/arm64.xspec> [--simd]\n";
        return 2;
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto loaded = spec::loadSpecFile(argv[1]);
    if (!loaded) {
        std::cerr << loaded.error().format() << '\n';
        return 1;
    }
    const auto& engine = *loaded.value();
    if (engine.program().arch != xdec::Arch::AArch64 || engine.program().insnWidth != 32
        || engine.program().endian != xdec::Endian::Little) {
        std::cerr << "Expected the little-endian ARM64 spec\n";
        return 2;
    }
    return execute ? simd(engine) : batch(engine);
}
