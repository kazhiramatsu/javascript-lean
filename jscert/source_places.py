"""Finite source preallocations and their observable Lean addresses."""

import re

if __package__:
    from .source_language import DATA, require
    from .source_render import HEAD, TAIL
else:
    from source_language import DATA, require
    from source_render import HEAD, TAIL


def placements(language, root):
    initial = (root / "JInitial.lean").read_text().split("def preNames :=", 1)[0]
    present = re.findall(r'"(prealloc_[a-z0-9_]+)"', initial)
    require(len(present) == len(set(present)) == 74, "unexpected initial allocation table")
    concrete = {}
    for ctor, sig in language.ctors.items():
        if sig[-1] != "prealloc":
            continue
        base = "Prealloc." + ctor
        if len(sig) == 1:
            concrete[ctor] = base
        else:
            require(sig[0] in ("mathop", "native_error") and len(sig) == 2, "unknown allocation family")
            for sub, kind in language.ctors.items():
                if kind == sig[:-1]:
                    name = ctor + "_" + sub.removeprefix(sig[0] + "_")
                    concrete[name] = f"({base} {DATA[sig[0]]}.{sub})"
    require(len(concrete) == 82 and set(present) <= set(concrete), "source preallocation domain")
    return [(key, concrete[key], i, i < len(present)) for i, key in enumerate(
        present + sorted(set(concrete) - set(present)))]


def render(rows):
    source = ["import JSourceSyntax", "import JInitial", "", HEAD,
              "open Concrete", "",
              "/-- The extra names fit below the allocation offset. They are",
              "reserved by this injection, not installed in the initial heap. -/",
              "def reservedNames : List String := ["]
    source.extend([",\n".join(f'  "{k}"' for k, _, _, active in rows if not active) + "]", "",
                   "def placement : Prealloc → Nat × String"])
    source.extend(f'  | {value} => ({i},"{k}")' for k, value, i, _ in rows)
    source.extend(["", "def allocationOrder : List Prealloc := [",
                   ",\n".join("  " + value for _, value, _, _ in rows) + "]", "",
                   "theorem projection (p : Prealloc) :",
                   "    allocationOrder[(placement p).1]? = some p ∧",
                   "    (preNames ++ reservedNames)[(placement p).1]? = some (placement p).2 := by",
                   "  cases p with"])
    for k in dict.fromkeys(v.split()[0].lstrip("(").split(".")[1] for _, v, _, _ in rows
                           if v.startswith("(")):
        source.append(f"  | {k} sub => cases sub <;> exact ⟨rfl,rfl⟩")
    source.extend(["  | _ => exact ⟨rfl,rfl⟩", "", "theorem distinctNames :",
                   "    (preNames ++ reservedNames).Nodup := by decide +kernel", "",
                   "theorem nameCounts : preNames.length = 74 ∧ reservedNames.length = 8 := ⟨rfl,rfl⟩",
                   TAIL, "#print axioms JsProof.JSCert.Source.projection",
                   "#print axioms JsProof.JSCert.Source.distinctNames",
                   "#print axioms JsProof.JSCert.Source.nameCounts", ""])
    return "\n".join(source)
