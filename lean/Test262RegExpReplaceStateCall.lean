import Test262RegExpAttributes
import Test262RegExpSubstitution

/-! Named replacement calls reuse the same literal slots, accessor
closures and mutable lastIndex seen by the preceding statements.
A replacement value in this fragment is always a primitive. Its
conversion still follows the subject conversion under the ordinary conversion rules. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpReplaceState
open Objects
open Values (Datum)
open RegExpClosures (Runner Semantics Sound Frame Request Observation)
open RegExpSubstitution (applyCall Applied)

def invoke (d : Datum) : Runner :=
  fun x i arg => applyCall (RegExpNamed.ops x) x.heap (.object i) arg (.primitive d)

def meaning (d : Datum) : Semantics :=
  fun x i arg => Applied (RegExpNamed.ops x) x.heap (.object i) arg (.primitive d)

theorem sound (d : Datum) : Sound (invoke d) (meaning d) :=
  fun ok => RegExpSubstitution.applied_iff.mp ok

theorem returns_text (hit : meaning d x i arg (.normal v,t)) :
    ∃ text, v = .primitive (.text text) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,text,_,_,_,_,_,_,_,same⟩ :=
    RegExpReplace.success (lib := RegExpNamed.ops x) (box := RegExpReplace.unboxed)
      (budget := RegExpSubstitution.budget) (h := x.heap) (receiver := .object i)
      (arg := arg) (repl := .primitive d) (v := v) (t := t) hit
  exact ⟨text,same⟩

inductive Statement where
  | base (s : RegExpAttributes.Statement)
  | use (request : Request) (replacement : Datum) (goal : Observation)
  deriving Lean.ToExpr

def required : RegExpAttributes.Statement → List RegExpMatch.Lookup
  | .standard (.command (.disable _)) => RegExpAttributes.method
  | _ => []

def step (x : Frame) : Statement → Option Frame
  | .base s =>
    if RegExpMatch.resolve x.heap (required s) then RegExpAttributes.step x s else none
  | .use r d goal => RegExpClosures.apply .replace (invoke d) x r goal

inductive Step (x : Frame) : Statement → Frame → Prop where
  | base : RegExpMatch.Resolved x.heap (required s) → RegExpAttributes.Step x s t →
      Step x (.base s) t
  | use : RegExpClosures.Applied .replace (meaning d) x r goal t → Step x (.use r d goal) t

theorem stepped (ok : step x s = some t) : Step x s t := by
  cases s with
  | base s =>
    rw [step] at ok
    split at ok
    next found => exact .base (RegExpMatch.resolved found) (RegExpAttributes.stepped ok)
    next => cases ok
  | use r d goal => exact .use (RegExpClosures.applied (sound d) ok)

end JsProof.Test262.RegExpReplaceState
