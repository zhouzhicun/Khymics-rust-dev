// This file is appended to the generated methods inside class Program.
static int checks;

static void Expect(long got, BigInteger value, int bits = 64)
{
    var width = BigInteger.One << bits;
    var low = (value % width + width) % width;
    var want = low >= width / 2 ? low - width : low;
    if (got != want)
        throw new Exception($"got {got}, expected {want} in {bits} bits");
    checks++;
}

static void Main()
{
    long[] edge = {
        0, 1, -1, 2, 31, 32, 33, 63, 64, 65, 127, 128, -32, -64,
        int.MinValue, int.MaxValue, uint.MaxValue, long.MinValue, long.MaxValue
    };
    foreach (var a in edge)
    foreach (var b in edge)
    {
        int i = (int)a, j = (int)b;
        foreach (var c in edge)
        {
            BigInteger s = (BigInteger)i * j;
            BigInteger u = (BigInteger)(uint)i * (uint)j;
            Expect(smull(i, j, c), s);
            Expect(smnegl(i, j, c), -s);
            Expect(smaddl(i, j, c), c + s);
            Expect(smsubl(i, j, c), c - s);
            Expect(umull(i, j, c), u);
            Expect(umnegl(i, j, c), -u);
            Expect(umaddl(i, j, c), c + u);
            Expect(umsubl(i, j, c), c - u);
        }
        Expect(lsr32(i, j, 0), (BigInteger)(uint)i >> (j & 31), 32);
        Expect(lsr64(a, b, 0), (BigInteger)(ulong)a >> (j & 63));
        Expect(asr32(i, j, 0), (BigInteger)i >> (j & 31), 32);
        Expect(asr64(a, b, 0), (BigInteger)a >> (j & 63));
    }
    Console.WriteLine($"PASS {checks} generated arithmetic checks");
    CheckConditions(edge);
    CheckMinMax();
    CheckRounding();
}
}
