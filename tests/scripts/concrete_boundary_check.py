#!/usr/bin/env python3
"""R18 source census: discarded witnesses and fabricated concrete defaults."""
import argparse
from pathlib import Path
import re

ROOTS = ('src', 'crates/cranelisp-types/src', 'crates/cranelisp-typecheck/src',
         'crates/cranelisp-backend/src')



def code_only(source):
    # Preserve offsets, newlines and code punctuation; erase comments/literals.
    raw_literal = re.compile(r'(?:br|r)(#*)"')
    char_literal = re.compile(r"'(?:\\.|[^'\\])'")
    out = list(source)
    i = 0
    while i < len(source):
        start = i
        if source.startswith('//', i):
            i = source.find('\n', i)
            if i < 0: i = len(source)
        elif source.startswith('/*', i):
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith('/*', i): depth += 1; i += 2
                elif source.startswith('*/', i): depth -= 1; i += 2
                else: i += 1
        elif (raw := raw_literal.match(source, i)):
            end = '"' + raw[1]
            j = source.find(end, i + len(raw[0]))
            i = len(source) if j < 0 else j + len(end)
        elif source[i] == '"' or (source[i] == "'" and char_literal.match(source, i)):
            quote = source[i]
            i += 1
            while i < len(source):
                if source[i] == '\\': i += 2
                elif source[i] == quote: i += 1; break
                else: i += 1
        else:
            i += 1
            continue
        for k in range(start, min(i, len(source))):
            if out[k] != '\n': out[k] = ' '
    return ''.join(out)


def block_end(code, opening):
    depth = 1
    for i in range(opening + 1, len(code)):
        if code[i] == '{': depth += 1
        elif code[i] == '}':
            depth -= 1
            if not depth: return i + 1
    return len(code)


def test_only(predicate):
    predicate = re.sub(r'\s+', '', predicate)
    if predicate == 'test':
        return True
    if predicate.startswith('all(') and predicate.endswith(')'):
        return 'test' in predicate[4:-1].split(',')
    return False


def gated_items(source):
    # code_only erases literal contents, so only test-support is read from source.
    code = code_only(source)
    for m in re.finditer(r'#\s*\[\s*cfg\s*\((.*?)\)\s*\]', code, re.S):
        original = source[m.start(1):m.end(1)]
        predicate = re.sub(r'\s+', '', original)
        allowed = (test_only(predicate) or predicate in
                   ('any(test,feature="test-support")',
                    'any(feature="test-support",test)'))
        if not allowed:
            continue
        item = re.match(r'\s*(?:#\[[^]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?(?:(mod)\s+(\w+)|fn\s+\w+|impl\b)', code[m.end():])
        if not item:
            continue
        start = m.end() + item.end()
        opening = code.find('{', start)
        semi = code.find(';', start)
        if item[1] and semi >= 0 and (opening < 0 or semi < opening):
            yield m.start(), semi + 1, item[2]
        elif opening >= 0:
            yield m.start(), block_end(code, opening), None


def production_code(path, source):
    chars = list(code_only(source))
    for start, end, _ in gated_items(source):
        for i in range(start, end):
            if chars[i] != '\n': chars[i] = ' '
    return ''.join(chars)


PATTERNS = {
    'production-lenient-walk': r'\blenient_from_expr\b',
    'unchecked-call': r'(?:^|[;{}])\s*(?:\w+::)*ConcreteType\s*::\s*from_type\s*\((?:[^()]|\([^()]*\))*\)\s*(?:\.\s*ok\s*\(\))?\s*;',
    'discarded-witness': r'\blet\s+_\s*=\s*(?:\w+::)*ConcreteType\s*::\s*from_type\s*\([^;]*;',
    'erased-witness-error': r'\bConcreteType\s*::\s*from_type\s*\([^;]*?\.\s*unwrap_or_default\s*\(',
    'type-default': r'\b(?:ConcreteType|Type)\s*::\s*default\s*\(',
    'fallback-type': r'\.\s*(?:unwrap_or|unwrap_or_else|map_or|map_or_else)\s*\(\s*(?:\|[^|]*\|\s*)?(?:\{\s*)?(?:ConcreteType|Type)\s*::\s*(?!Var\b)',
    'typed-default': r'\blet\s+\w+\s*:\s*(?:ConcreteType|Type)\s*=\s*[^;]*?(?:Default\s*::\s*default\s*\(|\.\s*unwrap_or_default\s*\()',
}


def inspect(root):
    files = sorted({p for entry in ROOTS for p in (root / entry).rglob('*.rs')})
    excluded = set()
    for p in files:
        for _, _, module in gated_items(p.read_text()):
            if module is None:
                continue
            base = p.parent if p.name in ('lib.rs', 'main.rs', 'mod.rs') else p.with_suffix('')
            excluded.add(base / (module + '.rs'))
            excluded.update((base / module).rglob('*.rs'))
    findings = []
    for path in files:
        if path in excluded: continue
        code = production_code(path.relative_to(root), path.read_text())
        for label, pattern in PATTERNS.items():
            for match in re.finditer(pattern, code, re.S):
                line = code[:match.start()].count('\n') + 1
                findings.append(f'{path.relative_to(root)}:{line}: {label}')
    return findings


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--root', type=Path, required=True)
    args = parser.parse_args()
    findings = inspect(args.root)
    print('\n'.join(findings) if findings else 'R18 census: no unapproved discarded witness or type default')
    raise SystemExit(bool(findings))
