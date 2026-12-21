"""The operations the page offers, collected from the views along a trace: a list to compare with the kept one, so that an
operation nobody wrote down as a requirement does not go unnoticed when it disappears.

    python inventory.py <ui-native> <data> <trace>      prints one line per kind of place, control, label and events
"""
import re
import subprocess
import sys
from pathlib import Path

SEP = "\x1f"
START = "B" + SEP + "app" + SEP
found = set()


class Reader:
    def __init__(self, tokens):
        self.t, self.i = tokens, 0

    def take(self, n):
        r = self.t[self.i:self.i + n]
        self.i += n
        return r

    def element(self):
        """Reads one element: the kind of thing it states, if it states one, and the controls directly in it."""
        k = self.take(1)[0]
        if k == "T":
            self.take(1)
            return "", []
        if k == "F":
            ws = self.take(2 * int(self.take(1)[0]))
            m = re.match("目的|目標|手段|条件|命題", ws[1])
            return (m.group(0) if m else "要件"), []
        if k == "B":
            name, _, n = self.take(3)
            inner = [self.element() for _ in range(int(n))]
            word = next((w for w, _ in inner if w), "")
            found.update(f"{name} {word} | {c}" for _, cs in inner for c in cs)
            return "", []
        kind, label = self.take(2)
        if k == "S":
            self.take(3)
        on, n = self.take(2)
        inner = [self.element() for _ in range(int(n))]
        return next((w for w, _ in inner if w), ""), [f"{kind} {label} ({on})"]


out = subprocess.run([str(Path(sys.argv[1]).resolve()), "run", sys.argv[2], sys.argv[3], "300"], capture_output=True,
                     stdin=subprocess.DEVNULL, check=True).stdout.decode("utf-8")
for view in out.split(START)[1:]:
    Reader((START + view).split(SEP)).element()
for x in sorted(found):
    print(x)
