"""Writes formal/Flowtract/LetterCase/Table.lean: which letters outside ASCII differ only in case.

    python scripts/make_letter_case.py > formal/Flowtract/LetterCase/Table.lean

Two letters count as the same when upper case, lower case or case folding of the Unicode database of this Python leads from one to the other. That is
more than BigQuery may do (it makes `ß` and `SS` the same, and the dotless `ı` and `i`): the table is used for refusals only.
Nothing is fetched. For developers only; the product never runs this.
"""
import sys
import unicodedata


def key(s):
    while True:
        t = s.casefold().upper().casefold()
        if t == s:
            return s
        s = t


def main():
    single, several = [], []
    for c in range(128, sys.maxunicode + 1):
        if 0xD800 <= c <= 0xDFFF:
            continue
        k = key(chr(c))
        if k == chr(c):
            continue
        if len(k) == 1:
            single.append((c, ord(k) - c))
        else:
            several.append((c, [ord(x) for x in k]))
    rows, left = [], single
    while left:
        lo, d = left[0]
        have = {c for c, e in left if e == d}
        runs = []
        for step in (1, 2):
            hi = lo
            while hi + step in have:
                hi += step
            runs.append(((hi - lo) // step, -step, hi, step))
        n, _, hi, step = max(runs)
        rows.append((lo, hi, step, d))
        taken = set(range(lo, hi + 1, step))
        left = [x for x in left if x[0] not in taken]
    out = sys.stdout
    out.reconfigure(encoding="utf-8", newline="\n")
    out.write("/-!\n# Flowtract.LetterCase.Table — letters outside ASCII that differ only in case\n\n"
              f"Written by scripts/make_letter_case.py from the Unicode database {unicodedata.unidata_version}. Do not edit.\n-/\n\nnamespace Flowtract.LetterCase\n\n")
    out.write("/-- 意味: 1 文字にそろう文字の範囲。最初の番号、最後の番号、間隔、そろえた文字の番号との差。 -/\ndef ranges : List (Nat × Nat × Nat × Int) :=\n  [")
    wrap(out, [f"({a}, {b}, {s}, {d})" for a, b, s, d in rows])
    out.write("/-- 意味: 2 文字以上にそろう文字の番号と、そろえた文字の番号の並び。例: `ß` は `s` 2 つになる。 -/\ndef several : List (Nat × List Nat) :=\n  [")
    wrap(out, [f"({c}, [{', '.join(map(str, k))}])" for c, k in several])
    out.write("end Flowtract.LetterCase\n")


def wrap(out, items):
    line = 3
    for i, x in enumerate(items):
        x += "]" if i == len(items) - 1 else ","
        if line + len(x) + 1 > 150:
            out.write("\n   ")
            line = 3
        out.write(("" if i == 0 else " ") + x)
        line += len(x) + 1
    out.write("\n\n")


main()
