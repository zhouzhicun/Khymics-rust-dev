"""Check the generated subset after 'khymics regress'. No game data is needed in git."""
import collections
import csv
import json
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
with (root / 'results.csv').open(encoding='utf-8') as src:
    rows = list(csv.DictReader(src))
counts = collections.Counter()
issues = []
seen = set()
# Delimiters inside strings, UTF-16 character literals and line comments
# are data. Consume one complete character escape, never a bare quote.
strings = re.compile(r"""(?:"(?:[^"\\\r\n]|\\.)*"|'(?:[^'\\\r\n]|\\(?:['"\\0abfnrtv]|u[0-9a-fA-F]{4}))'|//[^\r\n]*)""")
temp = r'\b__(?:(?:x\d+|v\d+|sp|nzcv)_\d+|result_[0-9A-F]+|stack\d+)\b'
# A snapshot has two to four primitive or named enum components.
# Check the declaration syntax here. Type identity requires metadata.
component = r'@?(?!\d)\w+(?:\.@?(?!\d)\w+)*'
tuple_local = re.compile(r'^[ \t]*\(' + component + r'(?:, ' + component +
                         r'){1,3}\) (__[xv]\d+_\d+);$', re.M)
# A field loaded for boxing can be a primitive snapshot. Match only a
# complete declaration, never a return statement or a use in a cast.
primitive_local = re.compile(
    r'^[ \t]*(?:bool|char|sbyte|byte|short|ushort|int|uint|long|ulong|float|double)'
    r'[ \t]+(__[xv]\d+_\d+);$', re.M)
# Reference, enum and whole-value snapshots are declared at method scope.
# Only accept the generated type spelling, never a cast or a return.
named_snapshot = re.compile(
    r'^[ \t]*(?:string|object|global::' + component +
    r'(?:\[,*\])*)[ \t]+(__[xv]\d+_\d+);$', re.M)
# Managed ref/out stack locals and byref-like results have explicit types.
typed_local = re.compile(
    r'^[ \t]*(?!(?:dynamic|return|throw|goto|yield)\b)'
    r'(?:global::)?[\w@.]+(?:<[\w@.<> ,\[\]]+>)?(?:\[,*\])*[ \t]+(__(?:stack\d+|result_[0-9A-F]+));$', re.M)
for r in rows:
    key = r['package'], r['method_index']
    if key in seen:
        issues.append([key, "duplicate target"])
    seen.add(key)
    counts[r['status']] += 1
    if not r['source']:
        issues.append([key, r['diagnostic'] or r['status']])
        continue
    text = (root / r['source']).read_text(encoding='utf-8')
    if not text.strip() or text.count('Native.') != int(r['native_references']):
        issues.append([key, "empty body or Native count mismatch"])
    code = strings.sub('""', text)
    # Labels move with their block when a try region wraps existing code.
    labels = re.findall(r'^[ \t]*L_([0-9A-F]+):', code, re.M)
    targets = re.findall(r'goto L_([0-9A-F]+);', code)
    if set(targets) != set(labels) or len(labels) != len(set(labels)) or len(targets) != int(r['gotos']):
        issues.append([key, "labels"])
    decls = re.findall(r'dynamic (' + temp + ')', code)
    decls.extend(primitive_local.findall(code))
    decls.extend(named_snapshot.findall(code))
    if "__stack" in code or "__result_" in code:
        decls.extend(typed_local.findall(code))
    if ") __" in code:
        decls.extend(tuple_local.findall(code))
    if set(re.findall(temp, code)) - set(decls) or len(decls) != len(set(decls)):
        issues.append([key, "temp declarations"])
    if any(code.count(a) != code.count(b) for a, b in [('(', ')'), ('{', '}'), ('[', ']')]):
        issues.append([key, "unbalanced delimiter counts"])
    # C# rectangular array ranks such as T[,,] contain no argument list.
    expressions = re.sub(r'\[(?:\s*,){2,}\s*\]', '[]', code) if ',' in code else code
    if re.search(r'Native\.Missing\(\)|=\s*;|,\s*[,)]', expressions):
        issues.append([key, "empty argument or expression"])
    counts['bytes'] += len(text.encode('utf-8'))
    for k in ['instructions', 'blocks', 'edges', 'phis', 'invalid', 'skipped_words',
              'opaque', 'unresolved_calls', 'gotos', 'native_references']:
        counts[k] += int(r[k])
print(json.dumps(dict(targets=len(rows), packages=len({r['package'] for r in rows}),
                      counts=counts, issues=issues), indent=2))
sys.exit(int(bool(issues) or not rows))
