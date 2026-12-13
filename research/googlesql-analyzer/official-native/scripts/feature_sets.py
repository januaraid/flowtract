#!/usr/bin/env python3
"""List the language features of `EnableMaximumLanguageFeatures` of a release from options.proto (features
neither `in_development` nor `ideally_enabled = false`), and the difference between two releases.
usage: feature_sets.py <options.proto A> <options.proto B> <out.json>      (labels = file names)"""
import json, os, re, sys


def features(path):
    t = open(path, encoding="utf-8").read()
    e = t[t.index("enum LanguageFeature {"):]
    e = re.sub(r"//[^\n]*", "", e[:e.index("\n}\n")])
    allf, maxf = {}, []
    for m in re.finditer(r"\b(FEATURE_[A-Z0-9_]+)\s*=\s*(\d+)\s*(\[[^\]]*\])?\s*;", e):
        ann = m.group(3) or ""
        allf[m.group(1)] = int(m.group(2))
        if not re.search(r"in_development\s*[=:]\s*true", ann) and not re.search(r"ideally_enabled\s*[=:]\s*false", ann):
            maxf.append(m.group(1))
    return allf, maxf


a, b, out = sys.argv[1:]
(alla, maxa), (allb, maxb) = features(a), features(b)
doc = {"a": os.path.basename(a), "b": os.path.basename(b),
       "all_features": {"a": len(alla), "b": len(allb)}, "maximum": {"a": len(maxa), "b": len(maxb)},
       "maximum_only_in_a": sorted(set(maxa) - set(maxb)), "maximum_only_in_b": sorted(set(maxb) - set(maxa)),
       "enum_values_only_in_a": sorted(set(alla) - set(allb)), "enum_values_only_in_b": sorted(set(allb) - set(alla))}
json.dump(doc, open(out, "w", encoding="utf-8", newline="\n"), indent=1)
print(json.dumps(doc, indent=1))
