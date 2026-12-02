"""Check every .lean file against Palomar's source rules and scan for forbidden tokens.

Usage: python3 -I scripts/check_sources.py

* every .lean file outside .lake/.git starts with the `module` header (comments may precede it)
  and has at most 10,000 physical lines; `Challenge.lean` is at most 1,000 lines and 100 KiB;
* every file is at most 1 MiB, there are at most 32 files and 4 MiB in total (the bounds of the
  submission form's and HTTPS intake's preliminary scan, which reports "incomplete" beyond them);
* outside `Challenge.lean`, no forbidden token occurs in code once comments and string literals
  are removed: sorry, admit, axiom, native_decide, ofReduceBool, ofReduceNat, trustCompiler,
  unsafe, implemented_by, partial, extern, csimp.
"""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "ofReduceBool", "ofReduceNat",
             "trustCompiler", "unsafe", "implemented_by", "partial", "extern", "csimp"]
TOKEN = re.compile(r"(?<![A-Za-z0-9_'.])(" + "|".join(FORBIDDEN) + r")(?![A-Za-z0-9_'])")


def strip_comments_and_strings(text):
    """Replace Lean comments (nested block comments, line comments) and string literals."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    out.append("\n" if text[i] == "\n" else "")
                    i += 1
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def has_module_header(text):
    code = strip_comments_and_strings(text).lstrip(" \r\n")
    return re.match(r"module(?![A-Za-z0-9_'!?.])", code) is not None


def physical_lines(text):
    return text.count("\n") + (1 if text and not text.endswith("\n") else 0)


def main():
    files = sorted(p for p in ROOT.rglob("*.lean")
                   if not {".lake", ".git"} & set(p.relative_to(ROOT).parts))
    failures, total = [], 0
    print(f"{'file':40} {'bytes':>9} {'lines':>6}  module")
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        raw = p.read_bytes()
        text = raw.decode("utf-8")
        size, lines, header = len(raw), physical_lines(text), has_module_header(text)
        total += size
        print(f"{rel:40} {size:9d} {lines:6d}  {header}")
        if p.is_symlink():
            failures.append(f"{rel}: symbolic link")
        if not header:
            failures.append(f"{rel}: no module header")
        if lines > 10000:
            failures.append(f"{rel}: {lines} lines > 10,000")
        if size > 1024 * 1024:
            failures.append(f"{rel}: {size} bytes > 1 MiB intake scan bound")
        if rel == "Challenge.lean" and (lines > 1000 or size > 100 * 1024):
            failures.append("Challenge.lean exceeds 1,000 lines or 100 KiB")
        if rel != "Challenge.lean":
            code = strip_comments_and_strings(text)
            for m in TOKEN.finditer(code):
                line = code.count("\n", 0, m.start()) + 1
                failures.append(f"{rel}:{line}: forbidden token `{m.group(1)}`")
    print(f"{len(files)} files, {total} bytes ({total / 2**20:.3f} MiB)")
    if len(files) > 32 or total > 4 * 1024 * 1024:
        failures.append("more than 32 .lean files or 4 MiB in total")
    challenge = strip_comments_and_strings((ROOT / "Challenge.lean").read_text(encoding="utf-8"))
    print(f"Challenge.lean code tokens: sorry x{len(re.findall(r'(?<![A-Za-z0-9_])sorry(?![A-Za-z0-9_])', challenge))}"
          f" (the deliberate statement holes)")
    for f in failures:
        print("FAIL", f)
    print("OK" if not failures else f"{len(failures)} failure(s)")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
