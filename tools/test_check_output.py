"""Regression fixtures for check-output.py, independent of a Unity installation."""
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class CheckOutputTests(unittest.TestCase):
    def check(self, code, expected, gotos=0):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "method.cs").write_text(code, encoding="utf-8")
            row = dict(package="test", method_index=1, status="emitted", source="method.cs")
            row.update(dict.fromkeys("instructions blocks edges phis invalid skipped_words "
                                     "opaque unresolved_calls gotos native_references".split(), 0))
            row["gotos"] = gotos
            with (root / "results.csv").open("w", newline="", encoding="utf-8") as out:
                writer = csv.DictWriter(out, fieldnames=row)
                writer.writeheader()
                writer.writerow(row)
            result = subprocess.run(
                [sys.executable, str(Path(__file__).with_name("check-output.py")), folder],
                text=True, capture_output=True, check=False,
            )
            self.assertEqual(result.returncode, int(bool(expected)), result.stderr)
            self.assertEqual([issue[1] for issue in json.loads(result.stdout)["issues"]], expected)

    def test_aggregate_initialization_and_rectangular_bounds(self):
        init="    global::Value __stack0 = default;\n"
        array="    global::Value[,] __shape76;\n"
        body="    __stack0.x = __shape76[0, 1].x;"
        self.check(init+array+body, [])
        for decl in [init, array, init+array+init, array+init+array, init.replace(" = default", " == default")+array]:
            self.check(decl+body, ["temp declarations"])

    def test_indented_labels_in_try(self):
        body = "try {\n    goto L_AF;\n    L_AF: return;\n} catch { throw; }"
        self.check(body, [], gotos=1)
        self.check(body.replace("    L_AF:", "    L_AC:"), ["labels"], gotos=1)
        self.check(body.replace("    L_AF:", "L_AF:\n    L_AF:"), ["labels"], gotos=1)
        self.check(body.replace("    L_AF:", "//  L_AF:"), ["labels"], gotos=1)
        self.check(body.replace("    goto L_AF;", ""), ["labels"])
        self.check(body, ["labels"])

    def test_delimiters_in_character_literals_and_comments(self):
        self.check(r"""F('(', '}', '[', ',', '"', '\'', '\\', '\uD800', '\n', '\0');
G("O'Brien // ]"); // delimiter ] and " do not extend past this line
H('(', '(', '(', '\'');""", [])

    def test_primitive_snapshots_require_one_declaration(self):
        self.check("bool __x8_1;\nfloat __v2_3;\nF(__x8_1, __v2_3);", [])
        self.check("int __x8_1;\ndynamic __x8_1;", ["temp declarations"])
        self.check("return __x8_1;", ["temp declarations"])
        self.check("F((int)__x8_1);", ["temp declarations"])
        self.check("F(\"bool __x8_1;\");\nF(__x8_1);", ["temp declarations"])

    def test_closed_snapshots_and_array_elements(self):
        decl = "global::A.Map<int, global::B.List<string[]>>[] __x1_3;"
        self.check("byte[] __x2_4;\n" + decl + "\nF(__x2_4, __x1_3);", [])
        self.check(decl + "\ndynamic __x1_3;", ["temp declarations"])
        for label in ("return", "global::A<int", "global::A<>", "global::A<int>>",
                      "global::A<bad>", "return global::A", "(global::A<int>)"):
            self.check(label + " __x1_3;", ["temp declarations"])

    def test_open_snapshots_require_declared_parameters(self):
        body = ("static T[] Read<T, V>() {\n"
                "T[] __x0_73;\n"
                "global::A.List<V> __x1_80;\n"
                "__Closure<T> __x2_81;\n"
                "return __x0_73;\n}")
        self.check(body, [])
        for other in (body.replace("List<V>", "List<U>"),
                      body.replace("__Closure<T>", "__Closure<T"),
                      body.replace("Read<T, V>()", "Read()"),
                      "Call<T>();\nT __x0_1;",
                      "void Read() {\nCall<T>();\nT __x0_1;\n}"):
            self.check(other, ["temp declarations"])

    def test_character_literals_cannot_mask_real_errors(self):
        self.check("F('(', ']'); G(1;", ["unbalanced delimiter counts"])
        self.check("F('\"', , '\"');", ["empty argument or expression"])
        self.check("F('\\''); // next line\nG(__x0_1);", ["temp declarations"])


if __name__ == "__main__":
    unittest.main()
