import Test262StringOverrideSetup

/-! The conversion and the observations are separated by the actual
restoring assignment. Results obtained under the temporary prototype
survive that mutation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringOverride
open Objects
open StringScripts (World getter)
open StringCreation (Test)

structure Program where
  owner : Family
  body : StringSplitOrder.Body
  input : Family
  construct : Bool
  tests : List Test
  deriving Lean.ToExpr

def execute (p : Program) := do
  let (old,f) ← patch p.owner p.body
  let (.normal v,t) ← StringHint.applyString (realm f) f.heap p.construct p.input.input | none
  let u ← restore p.owner t old
  StringCreation.inspect v u p.tests

def Runs (p : Program) (w : World) :=
  ∃ old f v t u, Patched p.owner p.body old f ∧
    StringHint.Applied (realm f) f.heap p.construct p.input.input (.normal v,t) ∧
    Restored p.owner t old u ∧
    Get getter u p.owner.id Conversion.toStringKey (.object p.owner.id) 3
      (.normal (.object p.owner.method),u) ∧
    StringCreation.Inspected v u p.tests w

theorem ran (ok : execute p = some w) : Runs p w := by
  obtain ⟨⟨old,f⟩,installed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,call,after⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | typeError | throwValue => cases after
  | normal v =>
    obtain ⟨u,done,obs⟩ := Assign.bind_some_iff.mp after
    have before := patched installed
    have recovered := restored done
    exact ⟨old,f,v,t,u,before,StringHint.applied call,recovered,
      before.1 ▸ back_to_original recovered,StringCreation.inspect_iff.mp obs⟩

def Verified (p : Program) := ∃ w, Runs p w
def check (p : Program) := (execute p).isSome

theorem verified (ok : check p = true) : Verified p := by
  cases trace : execute p with
  | none => rw [check,trace] at ok;cases ok
  | some h => exact ⟨h,ran trace⟩

end JsProof.Test262.StringOverride
