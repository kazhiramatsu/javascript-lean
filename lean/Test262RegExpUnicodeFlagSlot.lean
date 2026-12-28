import Test262RegExpUnicodeMatch
import Test262RegExpAttributes

/-! RegExpBuiltinExec checks internal [[OriginalFlags]]. An own data
property named unicode or unicodeSets can change the flags observed by
the global loop while the intrinsic matcher stays fixed. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeFlag
open Objects
open Values (Text)
open RegExpClosures (Frame core slots Runner Semantics Sound)
open StringScripts (World)
open StringMatchIterator (builtinExec)
open RegExpFlags (Flag)

def full (p : RegExpSyntax.Literal) :=
  p.flags.contains Flag.unicode.unit || p.flags.contains Flag.sets.unit

def library (x : Frame) (i : ObjectId) : Objects.RegExpMatches.Ops StringScripts.State :=
  let old := RegExpNamed.ops x
  if (x.pattern i).any full then
    let op := RegExpUnicode.dispatch (core x) (slots x) builtinExec
    {old with exec := {op with getter := RegExpNamed.getter x}}
  else old

theorem original {x : Frame} (slot : x.pattern i = some p) (s : Text) (h : World) :
    (library x i).exec.builtin h i s =
      if full p then RegExpUnicode.run .ecma2025 (core x) p.code h i s
      else RegExpCore.run (core x) p.code h i s := by
  have hit := (RegExpNamed.brand slot).2
  dsimp only [library]
  rw [slot,show (some p).any full = full p from rfl]
  cases full p with
  | false =>
    change RegExpCore.builtin (core x) (slots x) h i s = RegExpCore.run _ _ _ _ _
    rw [RegExpCore.builtin,hit]
  | true =>
    change RegExpUnicode.builtin (core x) (slots x) h i s = RegExpUnicode.run _ _ _ _ _ _
    rw [RegExpUnicode.builtin,hit]

theorem visible {S : Type} {h : Heap S} {f : Flag} {call : Calls S} {out : Outcome S Text}
    (node : h.node i = some o) (data : o.own f.key = some (.data value w e c))
    (next : RegExpFlags.Steps call i (fuel+1) fs h out) :
    RegExpFlags.Steps call i (fuel+1) (f :: fs) h
      (out.map (RegExpFlags.prepend f (Properties.truthy value))) :=
  .next ⟨_,.own node data,.data⟩ next

inductive Method where
  | hit
  | replace (template : Text)
  deriving Lean.ToExpr

def Method.kind : Method → RegExpProtocol.Kind
  | .hit => .matches
  | .replace _ => .replace

def invoke : Method → Runner
  | .hit => fun x i arg => Objects.RegExpMatches.run (library x i) x.heap (.object i) arg
  | .replace r => fun x i arg => RegExpSubstitution.applyCall (library x i)
      x.heap (.object i) arg (.primitive (.text r))

def Called : Method → Semantics
  | .hit => fun x i arg => Objects.RegExpMatches.Executed (library x i) x.heap (.object i) arg
  | .replace r => fun x i arg => RegExpSubstitution.Applied (library x i)
      x.heap (.object i) arg (.primitive (.text r))

theorem sound (m : Method) : Sound (invoke m) (Called m) := by
  cases m with
  | hit =>
    intro x i arg out ok
    exact (Objects.RegExpMatches.run_iff (ops := library x i) (h := x.heap)
      (v := .object i) (arg := arg) (out := out)).mp ok
  | replace => exact fun ok => RegExpSubstitution.applied_iff.mp ok

end JsProof.Test262.RegExpUnicodeFlag
