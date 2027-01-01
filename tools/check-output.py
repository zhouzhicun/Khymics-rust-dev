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
temp = r'\b__(?:(?:x\d+|v\d+|sp|nzcv)_\d+|result_[0-9A-F]+|stack\d+|shape\d+)\b'
# A snapshot has two to four primitive or named enum components.
# Check the declaration syntax here. Type identity requires metadata.
component = r'@?(?!\d)\w+(?:\.@?(?!\d)\w+)*'
tuple_local = re.compile(r'^[ \t]*\(' + component + r'(?:, ' + component +
                         r'){1,3}\) (__[xv]\d+_\d+);$', re.M)
# Snapshots can also use method parameters and generated nested types.
# Parse generic arguments with a depth bound. A prefix regex would count
# expressions or partially formed generic types as valid declarations.
named_snapshot = re.compile(
    r'^[ \t]*([^;\n\r]+?)[ \t]+(__[xv]\d+_\d+);$', re.M)
snapshot_type = re.compile(
    r'(?:global::' + component +
    r'|(?:__[a-zA-Z_]\w*(?=<))'
    r'|(?:bool|char|sbyte|byte|short|ushort|int|uint|long|ulong|float|double|string|object)\b)')
array_rank = re.compile(r'\[,*\]')


# Only identifiers declared on this method are legal open type arguments.
# Inspect the declaration before the body, never a generic call inside it.
generic_method = re.compile(
    r'\b\w+<(@?(?!\d)\w+(?:, *@?(?!\d)\w+)*)>\s*\(')
identifier = re.compile(r'@?(?!\d)\w+')


def type_end(label, parameters, pos=0, depth=0):
    if depth >= 12:
        return None
    match = snapshot_type.match(label, pos)
    if not match:
        match = identifier.match(label, pos)
        if not match or match.group() not in parameters:
            return None
    end = match.end()
    if label.startswith('<', end) and label.startswith(('global::', '__'), pos):
        end = type_end(label, parameters, end + 1, depth + 1)
        while end is not None and label.startswith(', ', end):
            end = type_end(label, parameters, end + 2, depth + 1)
        if end is None or not label.startswith('>', end):
            return None
        end += 1
    while (rank := array_rank.match(label, end)):
        end = rank.end()
    return end


def snapshots(code):
    header, brace, _ = code.partition('{')
    match = brace and ';' not in header and generic_method.search(header)
    parameters = {s.strip() for s in match[1].split(',')} if match else set()
    for label, name in named_snapshot.findall(code):
        if type_end(label, parameters) == len(label):
            yield name

# Managed ref/out stack locals and byref-like results have explicit types.
typed_local = re.compile(
    r'^[ \t]*(?!(?:dynamic|return|throw|goto|yield)\b)'
    r'(?:global::)?[\w@.]+(?:<[\w@.<> ,\[\]]+>)?(?:\[,*\])*[ \t]+(__(?:stack\d+|shape\d+|result_[0-9A-F]+))(?: = default)?;$', re.M)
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
    decls.extend(snapshots(code))
    if "__stack" in code or "__shape" in code or "__result_" in code:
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
