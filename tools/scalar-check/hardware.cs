using System;
class Program
{
    // METHODS
    static int checks;
    static void Check<T>(T got, T expected, string op) where T : struct
    {
        // Ignore only NaN payload and sign. Signed zero still matters.
        bool ok = (got, expected) switch
        {
            (float a, float b) => float.IsNaN(a) && float.IsNaN(b)
                || BitConverter.SingleToInt32Bits(a) == BitConverter.SingleToInt32Bits(b),
            (double a, double b) => double.IsNaN(a) && double.IsNaN(b)
                || BitConverter.DoubleToInt64Bits(a) == BitConverter.DoubleToInt64Bits(b),
            _ => got.Equals(expected)
        };
        if (!ok) throw new Exception($"{op} #{checks} generated {got}, ARM64 returned {expected}");
        checks++;
    }

    static int divideByZero, overflow;
    static void CheckInteger<T>(Func<T> emitted, T native, long x, long y,
        bool signed, bool wide, bool rem, string op) where T : struct
    {
        // Only the original C# operator defines the managed fault. Both
        // registers can be wider than the word actually used by the opcode.
        Type fault = null;
        try
        {
            if (wide && signed) _ = rem ? x % y : x / y;
            else if (wide) _ = rem ? (ulong)x % (ulong)y : (ulong)x / (ulong)y;
            else if (signed) _ = rem ? (int)x % (int)y : (int)x / (int)y;
            else _ = rem ? (uint)x % (uint)y : (uint)x / (uint)y;
        }
        catch (DivideByZeroException) { fault = typeof(DivideByZeroException); }
        catch (OverflowException) { fault = typeof(OverflowException); }
        if (fault == null)
        {
            Check(emitted(), native, op);
            return;
        }
        try { emitted(); }
        catch (Exception e) when (e.GetType() == fault)
        {
            if (fault == typeof(OverflowException)) overflow++;
            else divideByZero++;
            return;
        }
        throw new Exception($"{op} failed to throw {fault} for ({x}, {y})");
    }

    static void Compare(long x, long y, long z)
    {
        int xint = (int)x, yint = (int)y;
        long xlong = x, ylong = y, zlong = z;
        float xfloat = BitConverter.Int32BitsToSingle(xint);
        float yfloat = BitConverter.Int32BitsToSingle(yint);
        float zfloat = BitConverter.Int32BitsToSingle((int)z);
        double xdouble = BitConverter.Int64BitsToDouble(x);
        double ydouble = BitConverter.Int64BitsToDouble(y);
        double zdouble = BitConverter.Int64BitsToDouble(z);
        // CALLS
    }

    static void Main()
    {
        long[] edge = { 0, 1, 2, -1, -2, 127, -128, int.MinValue, int.MaxValue, uint.MaxValue,
            long.MinValue, long.MaxValue, 0x3f800000, 0x3f800001, 0x3f7ffffe, 0x7f800000,
            0xff800000, 0x7fc00000, 0x7f7fffff, 0x800000, 0x3ff0000000000000, 0x3ff0000000000001,
            0x3feffffffffffffe, 0x7ff0000000000000, 0x7ff8000000000000, 0x7fefffffffffffff };
        foreach (long a in edge)
        foreach (long b in edge)
        foreach (long c in new[] { 0L, 0x3f800000L, 0x3ff0000000000000L, a }) Compare(a, b, c);
        var r = new Random(2419);
        var bytes = new byte[24];
        for (int i = 0; i < 8192; i++)
        {
            r.NextBytes(bytes);
            Compare(BitConverter.ToInt64(bytes,0), BitConverter.ToInt64(bytes,8),
                BitConverter.ToInt64(bytes,16));
        }
        if (divideByZero == 0 || overflow == 0) throw new Exception("Missing division fault coverage");
        Console.WriteLine($"PASS {divideByZero} divide-by-zero and {overflow} overflow checks against managed operators");
        Console.WriteLine($"PASS {checks} generated results compared with ARM64 hardware");
    }
}
