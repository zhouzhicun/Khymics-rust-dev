// Compare numeric results bit-for-bit, including the sign of zero. For
// quiet NaNs the check deliberately makes no assumption about payloads.
static void CheckMinMax()
{
    int count = 0;
    void Run<T>(T[] values, Func<T, ulong> bits, Func<T, T, T> min, Func<T, T, T> max,
                Func<T, T, T> minNum, Func<T, T, T> maxNum) where T : IFloatingPointIeee754<T>
    {
        foreach (var a in values)
        foreach (var b in values)
        {
            void Verify(Func<T, T, T> op, bool maximum, bool numeric)
            {
                T expected;
                if (T.IsNaN(a) || T.IsNaN(b))
                    expected = !numeric ? T.NaN : T.IsNaN(a) ? b : a;
                else if (a == T.Zero && b == T.Zero)
                {
                    bool negative = maximum ? T.IsNegative(a) && T.IsNegative(b)
                                            : T.IsNegative(a) || T.IsNegative(b);
                    expected = negative ? T.NegativeZero : T.Zero;
                }
                else
                    expected = (maximum ? a > b : a < b) ? a : b;
                T got = op(a, b);
                if (T.IsNaN(expected) ? !T.IsNaN(got) : bits(got) != bits(expected))
                    throw new Exception($"{op.Method.Name}({bits(a):X}, {bits(b):X}) returned " +
                                        $"{bits(got):X}, expected {bits(expected):X}");
                count++;
            }
            Verify(min, false, false);
            Verify(max, true, false);
            Verify(minNum, false, true);
            Verify(maxNum, true, true);
        }
    }

    float[] singles = {
        float.NegativeInfinity, float.MinValue, -3.5f, -1f, -float.Epsilon, -0f,
        0f, float.Epsilon, 1f, float.BitIncrement(1f), 3.5f, float.MaxValue,
        float.PositiveInfinity, BitConverter.UInt32BitsToSingle(0x7fc00001),
        BitConverter.UInt32BitsToSingle(0xffc00002)
    };
    double[] doubles = {
        double.NegativeInfinity, double.MinValue, -3.5, -1, -double.Epsilon, -0.0,
        0.0, double.Epsilon, 1, double.BitIncrement(1), 3.5, double.MaxValue,
        double.PositiveInfinity, BitConverter.UInt64BitsToDouble(0x7ff8000000000001),
        BitConverter.UInt64BitsToDouble(0xfff8000000000002)
    };
    Run(singles, x => BitConverter.SingleToUInt32Bits(x), fmin32, fmax32, fminnm32, fmaxnm32);
    Run(doubles, BitConverter.DoubleToUInt64Bits, fmin64, fmax64, fminnm64, fmaxnm64);
    Console.WriteLine($"PASS {count} generated floating-point min/max checks");
}
