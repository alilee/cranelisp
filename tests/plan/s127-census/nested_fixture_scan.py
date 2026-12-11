#!/usr/bin/env python3
"""Count test functions whose fixture writes a nested module file with no
declaring parent in the same function.

Spec section 8.1.1 makes a dotted module accessible only when each ancestor
has source and declares the next level. This is a text scan, so its count is
an upper bound on the fixtures that rule can refuse: a parent written by a
shared helper, a library search root, and a child the test never reaches as a
dotted module are all counted.

Run from the repository root: python3 tests/plan/s127-census/nested_fixture_scan.py
"""
import collections
import glob
import re


def undeclared(body):
    """Nested fixture paths of one function that lack a parent file or its
    `mod` declaration in that function's text."""
    found = []
    for path in set(re.findall(r'\.file\(\s*"((?:[\w-]+/)+[\w-]+)\.cl"', body)):
        segments = path.split("/")
        for i in range(1, len(segments)):
            parent, child = "/".join(segments[:i]), segments[i]
            if not re.search(r'"%s\.cl"' % re.escape(parent), body):
                found.append((path, "no %s.cl" % parent))
                break
            if not re.search(r"\(mod-? %s\b" % re.escape(child), body):
                found.append((path, "no (mod %s)" % child))
                break
    return found


def main():
    per_file = collections.Counter()
    rows = []
    for source in sorted(glob.glob("tests/*.rs")):
        text = open(source).read()
        for part in re.split(r"\n(?=(?:pub )?fn |#\[test\])", text):
            name = re.search(r"fn (\w+)", part)
            if not name:
                continue
            missing = undeclared(part)
            if missing:
                per_file[source] += 1
                rows.append((source, name.group(1), missing))
    print("%d functions in %d files" % (sum(per_file.values()), len(per_file)))
    for source, count in per_file.most_common():
        print("%3d %s" % (count, source))
    for source, name, missing in rows:
        print("%s::%s: %s" % (source, name, "; ".join("%s (%s)" % m for m in missing)))


if __name__ == "__main__":
    main()
