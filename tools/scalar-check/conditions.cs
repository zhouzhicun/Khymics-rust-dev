// AArch64 condition table, indexed by the original instruction encoding.
static int evaluations;

static void Match<T>(Func<T, T, int>[] tests, T a, T b, bool n, bool z, bool c, bool v)
{
    bool[] expected = {
        z, !z, c, !c, n, !n, v, !v, c && !z, !c || z,
        n == v, n != v, !z && n == v, z || n != v
    };
    for (int i = 0; i < expected.Length; ++i)
    {
        int got = tests[i](a, b);
        if (got != (expected[i] ? 1 : 0))
            throw new Exception($"{tests[i].Method.Name}({a}, {b}) returned {got}");
        ++evaluations;
    }
}

static void IntegerFlags<T>(Func<T,T,int>[] add, Func<T,T,int>[] sub,
                            Func<T,T,int>[] and, T a, T b, int bits)
{
    BigInteger x = Convert.ToInt64(a), y = Convert.ToInt64(b);
    BigInteger mod = BigInteger.One << bits, sign = mod / 2, mask = mod - 1;
    void Test(Func<T,T,int>[] p, BigInteger full, bool carry, bool arithmetic)
    {
        var low = full & mask;
        Match(p, a, b, low >= sign, low.IsZero, carry,
              arithmetic && (full < -sign || full >= sign));
    }
    Test(add, x + y, (x & mask) + (y & mask) >= mod, true);
    Test(sub, x - y, (x & mask) >= (y & mask), true);
    Test(and, x & y, false, false);
}

static void CheckConditions(long[] edge)
{
    foreach (var a in new[]{false, true})
    foreach (var b in new[]{false, true})
        Match(SubBool,a,b,!a && b,a == b,a || !b,false);
    foreach (var a in edge)
    foreach (var b in edge)
    {
        IntegerFlags(Add32, Sub32, And32, (int)a, (int)b, 32);
        IntegerFlags(Add64, Sub64, And64, a, b, 64);
        int x = (int)a, y = (int)b;
        long diff = (long)x - y;
        bool ov32 = diff < int.MinValue || diff > int.MaxValue;
        var diff64 = (BigInteger)a - b;
        Match(SubU32, (uint)a, (uint)b, (int)diff < 0, x == y, (uint)x >= (uint)y, ov32);
        Match(SubU64, (ulong)a, (ulong)b, a-b < 0, a == b, (ulong)a >= (ulong)b,
              diff64 < long.MinValue || diff64 > long.MaxValue);
        Match(SubLow, a, b, (int)diff < 0, x == y, (uint)x >= (uint)y, ov32);
        long extended = (long)(uint)b << 3;
        Match(SubExt, a, b, a-extended < 0, a == extended, (ulong)a >= (ulong)extended,
              (BigInteger)a-extended < long.MinValue);
        if (x != 0)
        {
            Match(GateSub,x,y,(int)diff < 0, x == y, (uint)x >= (uint)y, ov32);
            long sum = (long)x + y;
            Match(GateAdd,x,y,(int)sum < 0,(int)sum == 0,(ulong)(uint)x+(uint)y > uint.MaxValue,
                  sum < int.MinValue || sum > int.MaxValue);
        }
        else
        {
            Match(GateSub,x,y,true,false,true,false); // NZCV 0xA
            Match(GateAdd,x,y,false,true,false,true); // NZCV 0x5
        }
    }
    double[] fp = { -0.0, 0.0, 1, -1, double.Epsilon, -double.Epsilon,
                    double.MinValue, double.MaxValue, float.Epsilon,
                    double.PositiveInfinity, double.NegativeInfinity, double.NaN };
    foreach (var a in fp)
    foreach (var b in fp)
    {
        // FCMP encodes less, equal, greater, unordered as 8, 6, 2, 3.
        int bits = a < b ? 8 : a == b ? 6 : a > b ? 2 : 3;
        Match(F64, a, b, bits == 8, bits == 6, bits != 8, bits == 3);
        float x = (float)a, y = (float)b;
        bits = x < y ? 8 : x == y ? 6 : x > y ? 2 : 3;
        Match(F32, x, y, bits == 8, bits == 6, bits != 8, bits == 3);
        if (x == 0) bits = 6; // FCCMP fallback
        Match(GateFloat, x, y, bits == 8, bits == 6, bits != 8, bits == 3);
    }
    Console.WriteLine($"PASS {evaluations} generated condition checks");
}
