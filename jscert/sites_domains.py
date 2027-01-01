"""Synthesize a candidate left inverse for argument types of node operations.

The generated search tree is untrusted. Lean checks the candidate separately
for every constructor of Sign0 ... Sign31, with no assumption of unique tags.
Non-node operations are excluded only by their proved dispatch results.
"""
import json
import re
from collections import defaultdict
from pathlib import Path

import calls

NS = "JsProof.JSCert.Typed.SiteModel"


def table(name, rows, defs):
    # Length is a cheap first discriminator even for long common prefixes.
    # Comparisons inside each short bucket still use the whole exact key.
    by_size = defaultdict(list)
    for key, domain in rows:
        by_size[len(key.encode("utf-8"))].append((key, domain))
    for n, bucket in sorted(by_size.items()):
        binder = "p" if any(t == "p" for k, t in bucket) else "_p"
        lines = [f"private def {name}{n} (k : String) ({binder} : List Ty) : Option (List Ty) :="]
        for key, value in bucket:
            lines.append(f"  if k = {json.dumps(key,ensure_ascii=False)} then some {value} else")
        lines.append("  none\n")
        defs.append("\n".join(lines))

    def dispatch(chunk, indent):
        if len(chunk) == 1:
            return f"{indent}{name}{chunk[0]} k p"
        mid = len(chunk)//2
        left = dispatch(chunk[:mid], indent+"  ")
        right = dispatch(chunk[mid:], indent+"  ")
        return f"{indent}if k.utf8ByteSize < {chunk[mid]} then\n{left}\n{indent}else\n{right}"
    defs.append(f"private def {name} (k : String) (p : List Ty) : Option (List Ty) :=\n"
                + dispatch(sorted(by_size), "  ") + "\n")


def inventory():
    entries = {r["function"]: r for r in calls.table("totality.csv") if r["function"] != "elaborated"}
    raw = re.findall(r"\.apply \(\.group(\d+) \.(\w[\w']*)\)", Path("JFunctions.lean").read_text())
    groups = defaultdict(list)
    for group, fn in raw:
        groups[int(group)].append(entries[fn])
    calls.require(len(entries) == len(raw) == 1019 and {f for _,f in raw} == set(entries), "signature map")
    dynamic = {"sym42", "Some_1", "eqSection_1"}
    values = [(r["symbol"], "p" if name in dynamic else "[" + r["arguments"].replace(";",", ") + "]")
              for name,r in entries.items() if r["route"] == "node" and int(r["arity"])]
    calls.require(len(dict(values)) == len(values), "need arity-sensitive index")
    defs = []
    table("findArgs", sorted(values), defs)
    return defs, groups


PRE = """import JSiteLink

/-! Each nonempty node signature is checked against a candidate table.
Empty domains are disambiguated by arity. The polymorphic signatures for
pairs, Some and equality sections get their input types from the result. -/
namespace JsProof.JSCert.Typed.SiteModel
open Concrete Total
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

private def parameters : Ty → List Ty
  | .opt a | .predicate a => [a]
  | .pair a b => [a,b]
  | _ => []
"""

POST = """
def expected (k : String) (n : Nat) (s : Ty) : Option (List Ty) :=
  if n = 0 then some [] else findArgs k (parameters s)

/-- For constructors whose representations have a second, intrinsic
projection rule, both schemes must agree on the argument sorts. -/
def Layout (ts : List Ty) : Ty → Prop
  | .seq _ | .reply _ | .t_out => False
  | .opt a => ts = [] ∨ ts = [a]
  | .pair a b => ts = [a,b]
  | _ => True

structure NodeShape (k : String) (ts : List Ty) (s : Ty) : Prop where
  read : expected k ts.length s = some ts
  layout : Layout ts s
  form : ∀ xs : List T, xs.length = ts.length → Form s (.node k xs)

def Checked (k : String) (ts : List Ty) (s : Ty) : Prop :=
  route k ts.length = some (k,ts.length,"node") → NodeShape k ts s

theorem excluded {k ts s routeName}
    (h : route k (List.length ts) = some (k,ts.length,routeName))
    (miss : routeName ≠ "node") : Checked k ts s := by
  intro hit
  rw [h] at hit
  exact False.elim (miss (congrArg (fun p => p.2.2) (Option.some.inj hit)))

theorem NodeShape.view {k ts s u} (h : NodeShape k ts s) (v : View s u) :
    NodeShape k ts u := by
  cases v with
  | same => exact h
  | prog | stat | expr => exact ⟨h.read,trivial,fun _ _ => trivial⟩

end JsProof.JSCert.Typed.SiteModel
"""


def constructor(r, routes):
    fn = r["function"]
    if r["route"] != "node":
        idx = routes[r["symbol"], r["arity"]]
        return f"exact excluded r{idx} (by decide)"
    if fn == "sym42":
        return "exact fun _ => ⟨rfl,rfl,fun _ h => ⟨rfl,h⟩⟩"
    if fn == "None_0":
        return "exact fun _ => ⟨rfl,Or.inl rfl,fun xs h => Or.inl (by have : xs = [] := List.eq_nil_of_length_eq_zero h; rw [this]; rfl)⟩"
    if fn == "Some_1":
        return "exact fun _ => ⟨rfl,Or.inr rfl,fun xs h => Or.inr (by obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp h; exact ⟨v,by rw [hv]; rfl⟩)⟩"
    if r["result"] in (".t_funcbody",".t_prog"):
        return "exact fun _ => ⟨rfl,trivial,fun _ h => ⟨rfl,h⟩⟩"
    if r["result"] == ".t_literal":
        return "exact fun _ => ⟨rfl,trivial,fun _ h => Or.inr h⟩"
    return "exact fun _ => ⟨rfl,trivial,fun _ _ => trivial⟩"


def checks(ids, groups):
    routes = {(r["symbol"],r["arity"]): i for i,r in enumerate(calls.table('operations.csv'))}
    body = ["import JSiteDomain", f"namespace {NS}", "open Concrete Total",
            "set_option maxHeartbeats 4000000", "set_option maxRecDepth 16000", "set_option Elab.async false"]
    for group in ids:
        body.append(f"theorem checked{group} {{k ts s}} (h : Sign{group} k ts s) : Checked k ts s := by")
        body.append("  cases h with")
        for r in groups[group]:
            body.append(f'  | {r["function"]} => {constructor(r,routes)}')
    return "\n".join([*body, f"end {NS}", ""])


def build():
    defs, groups = inventory()
    modules = {"JSiteDomain.lean": "\n".join([PRE,*defs,POST])}
    for idx in range(4):
        modules[f"JSiteSign{idx}.lean"] = checks(range(8*idx,8*idx+8), groups)
    summary = [*(f"import JSiteSign{i}" for i in range(4)), "", f"namespace {NS}", "open Concrete Total",
               "theorem checked {k ts s} (sig : Signature k ts s) : Checked k ts s := by", "  cases sig with"]
    for i in range(32):
        summary.append(f"  | group{i} h => exact checked{i} h")
    summary.extend(["", f"end {NS}", ""])
    modules["JSiteSign.lean"] = "\n".join(summary)
    return modules


if __name__ == "__main__":
    for name, src in build().items():
        Path(name).write_text(src)
