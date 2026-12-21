"""Random event traces, chosen from the controls the native program offers after each step.

    python traces.py <ui-native> <data> <out trace> <steps> <seed>

The trace is grown in rounds: the native program prints the view after every line; the next events are taken from the
controls of the last view (and, one time in ten, an event at a place without a control, or a change of the page width).
"""
import random
import subprocess
import sys
from pathlib import Path

native, data, out, steps, seed = str(Path(sys.argv[1]).resolve()), sys.argv[2], Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed)
KIND = {"click": 0, "ArrowLeft": 1, "ArrowRight": 2, "drag": 3}


def controls(view):
    t, i, found = view.split("\x1f"), 0, []

    def walk(path):
        nonlocal i
        k = t[i]
        i += 1
        if k == "T":
            i += 1
        elif k == "F":
            i += 1 + 2 * int(t[i])
        else:
            i += {"B": 2, "C": 2, "S": 5}[k]
            if k != "B":
                found.append((path, t[i].split(" ")))
                i += 1
            n = int(t[i])
            i += 1
            for j in range(n):
                walk(path + [j])
    walk([])
    return found


lines = []
while len(lines) < steps:
    out.write_text("".join(x + "\n" for x in lines), newline="\n")
    p = subprocess.run([native, "run", data, str(out), "300"], capture_output=True, stdin=subprocess.DEVNULL, check=True)
    view = p.stdout.decode("utf-8")
    # a view holds line breaks of the texts: the last one starts at the last frame
    last = view[view.rindex("B\x1fapp\x1f"):]
    cs = controls(last)
    # events that leave the places of most controls as they are can go together
    for _ in range(4):
        r = rng.random()
        if r < 0.05:
            lines.append(f"w {rng.randrange(2)}")
        elif r < 0.10:
            lines.append(f"e {rng.randrange(3)}.{rng.randrange(9)} {rng.randrange(4)} {rng.randrange(900)}")
        else:
            path, on = rng.choice(cs)
            lines.append(f"e {'.'.join(map(str, path))} {KIND[rng.choice(on)]} {rng.randrange(900)}")
out.write_text("".join(x + "\n" for x in lines[:steps]), newline="\n")
print(f"{out}: {min(len(lines), steps)} events")
