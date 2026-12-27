import Test262LiteralEvalInput
import Test262StringFactoryRun

/-! Evaluate preceding arguments first, then direct eval and finally the
remaining arguments. No argument expression can replace the intrinsic.
Refusing string compilation leaves the call uncertified. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringEvalCall
open Objects
open Values (Datum Text)
open StringCalls (Input Arguments)
open StringScripts (World)

structure Args where
  prior : List Input
  source : Text
  later : List Input
  deriving Lean.ToExpr

def args (allow : Text → Bool) (a : Args) (h : World) :
    Option (List Objects.Value × World) := do
  let (first,t) ← StringCalls.args a.prior h
  let value ← LiteralEval.permitted allow a.source
  let (other,u) ← StringCalls.args a.later t
  return (first ++ .primitive value :: other,u)

def Evaluated (a : Args) (h : World) (vs : List Objects.Value) (u : World) :=
  ∃ first t value other, Arguments a.prior h first t ∧
    LiteralEval.Closed a.source value ∧ Arguments a.later t other u ∧
    vs = first ++ .primitive value :: other

theorem evaluated {allow : Text → Bool} (hit : args allow a h = some (vs,u)) :
    allow a.source = true ∧ Evaluated a h vs u := by
  obtain ⟨⟨first,t⟩,start,next⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨value,allowed,rest⟩ := Assign.bind_some_iff.mp next
  obtain ⟨⟨other,y⟩,afterEval,eq⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨yes,literal⟩ := LiteralEval.policy.mp allowed
  cases eq
  exact ⟨yes,first,t,value,other,StringCalls.evaluated start,LiteralEval.decoded literal,
    StringCalls.evaluated afterEval,rfl⟩

theorem denied {a : Args} {allow : Text → Bool} (no : allow a.source = false) (h : World) :
    args allow a h = none := by
  unfold args
  cases x : StringCalls.args a.prior h with
  | none => rfl
  | some pair =>
    obtain ⟨first,t⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind,LiteralEval.permitted]
    rw [no]
    rfl

end JsProof.Test262.StringEvalCall
