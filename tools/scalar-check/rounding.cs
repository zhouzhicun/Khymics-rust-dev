// Compute the rounded integer from the binary significand and remainder.
// The target operators never participate in the reference calculation.
static BigInteger Rounded(double v, char mode)
{
    ulong bits = BitConverter.DoubleToUInt64Bits(v);
    int e = (int)((bits >> 52) & 2047);
    BigInteger sig = (bits & ((1UL << 52) - 1)) | (e == 0 ? 0UL : 1UL << 52);
    int shift = 1075 - Math.Max(1, e);
    if (shift <= 0) return (v < 0 ? -sig : sig) << -shift;
    BigInteger unit = BigInteger.One << shift;
    BigInteger n = BigInteger.DivRem(sig, unit, out BigInteger rem);
    bool increment = mode switch {
        'M' => v < 0 && !rem.IsZero,
        'P' => v > 0 && !rem.IsZero,
        'A' => rem * 2 >= unit,
        'N' => rem * 2 > unit || (rem * 2 == unit && !n.IsEven),
        'Z' => false,
        _ => throw new Exception()
    };
    if (increment) n++;
    return v < 0 ? -n : n;
}

static void CheckRounding()
{
    int count = 0;
    static BigInteger Clamp(double x, BigInteger n, BigInteger min, BigInteger max)
    {
        if (double.IsNaN(x)) return 0;
        if (double.IsInfinity(x)) return x < 0 ? min : max;
        return BigInteger.Min(BigInteger.Max(min, n), max);
    }
    void Verify(double x, char mode, double fp, int i, uint u, long l, ulong ul)
    {
        BigInteger n = double.IsFinite(x) ? Rounded(x, mode) : 0;
        // Above 2^52 every finite double is integral. Avoid converting a
        // wide integer back to double when the input is already exact.
        double f = !double.IsFinite(x) || Math.Abs(x) >= 4503599627370496.0
            ? x : (n.IsZero && double.IsNegative(x) ? -0.0 : (double)n);
        if ((double.IsNaN(f) ? !double.IsNaN(fp) :
             BitConverter.DoubleToUInt64Bits(f) != BitConverter.DoubleToUInt64Bits(fp))
            || i != Clamp(x, n, int.MinValue, int.MaxValue)
            || u != Clamp(x, n, 0, uint.MaxValue)
            || l != Clamp(x, n, long.MinValue, long.MaxValue)
            || ul != Clamp(x, n, 0, ulong.MaxValue))
            throw new Exception($"Rounding {mode}({x:R}) produced {fp:R} {i} {u} {l} {ul}");
        count += 5;
    }
    void Test(double d)
    {
        BigInteger truncated = double.IsFinite(d) ? Rounded(d, 'Z') : 0;
        int signed = double.IsPositiveInfinity(d) ? int.MinValue
            : (int)Clamp(d, truncated, int.MinValue, int.MaxValue);
        uint word = unchecked((uint)signed);
        if (SelectI(d) != signed || SelectU(d) != word || SelectL(d) != word || SelectUL(d) != word)
            throw new Exception($"Word selection at {d:R} expected {signed} or {word}");
        count += 4;
        float s = (float)d;
        Verify(s, 'N', Round32NF(s), Round32NI(s), Round32NU(s), Round32NL(s), Round32NUL(s));
        Verify(s, 'A', Round32AF(s), Round32AI(s), Round32AU(s), Round32AL(s), Round32AUL(s));
        Verify(s, 'P', Round32PF(s), Round32PI(s), Round32PU(s), Round32PL(s), Round32PUL(s));
        Verify(s, 'M', Round32MF(s), Round32MI(s), Round32MU(s), Round32ML(s), Round32MUL(s));
        Verify(s, 'Z', Round32ZF(s), Round32ZI(s), Round32ZU(s), Round32ZL(s), Round32ZUL(s));
        Verify(d, 'N', Round64NF(d), Round64NI(d), Round64NU(d), Round64NL(d), Round64NUL(d));
        Verify(d, 'A', Round64AF(d), Round64AI(d), Round64AU(d), Round64AL(d), Round64AUL(d));
        Verify(d, 'P', Round64PF(d), Round64PI(d), Round64PU(d), Round64PL(d), Round64PUL(d));
        Verify(d, 'M', Round64MF(d), Round64MI(d), Round64MU(d), Round64ML(d), Round64MUL(d));
        Verify(d, 'Z', Round64ZF(d), Round64ZI(d), Round64ZU(d), Round64ZL(d), Round64ZUL(d));
    }
    foreach (double x in new[] { 0.0, double.Epsilon, float.Epsilon, .5, 1, 1.5, 2.5, 3.5,
        int.MaxValue, 2147483648.0, uint.MaxValue, 4294967296.0, 9223372036854775808.0,
        18446744073709551616.0, float.MaxValue, double.MaxValue, double.PositiveInfinity,
        double.NaN })
        foreach (double y in new[] { x, -x })
        {
            Test(y);
            Test(double.BitDecrement(y));
            Test(double.BitIncrement(y));
            Test(float.BitDecrement((float)y));
            Test(float.BitIncrement((float)y));
        }
    var random = new Random(173);
    byte[] bytes = new byte[8];
    for (int n = 0; n < 2048; n++)
    {
        random.NextBytes(bytes);
        Test(BitConverter.ToDouble(bytes, 0));
    }
    Console.WriteLine($"PASS {count} generated floating-point rounding checks");
}
