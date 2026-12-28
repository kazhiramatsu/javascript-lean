import Test262TryLoopTrace
import Test262LetLineRule

/-!
Edition 16 §14.7.1.1. Process labelled continue only in the loop whose label set contains the target. A distinct outer label stays pending through UpdateEmpty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryLoop
variable {V S : Type}

def receives (name : String) : List String → Bool
  | [] => false
  | y :: rest => if name = y then true else receives name rest

theorem receives_iff {name : String} {ls} : receives name ls = true ↔ name ∈ ls := by
  induction ls with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    rw [receives,List.mem_cons]
    by_cases h : name = x
    · rw [ite_eq_left h]
      exact ⟨fun _ => .inl h,fun _ => rfl⟩
    · rw [ite_eq_right h,ih]
      exact ⟨.inr,fun e => e.resolve_left h⟩

/-- LoopContinues treats a member of this label set like an unlabelled
continue. Break targets remain intact for LabelledEvaluation. -/
def route (ls : List String) : TryFlow.Result V → TryFlow.Result V
  | .next (some tag) slot =>
    if receives tag ls then .next none slot else .next (some tag) slot
  | other => other

def adapt (ls : List String) (action : TryFlow.Action S V) : TryFlow.Action S V :=
  fun s => do
    let (r,t) ← action s
    pure (route ls r,t)

theorem routed {ls act s t} {r : TryFlow.Result V}
    (hit : act s = some (r,t)) : adapt (S := S) ls act s = some (route ls r,t) := by
  rw [adapt,hit]
  rfl

theorem resume {ls name} (inside : name ∈ ls) (slot : Option V) (previous : V) :
    carry previous (route ls (.next (some name) slot)) = some (slot.getD previous) := by
  rw [route,ite_eq_left (receives_iff.mpr inside)]
  rfl

theorem outer {ls name} (outside : name ∉ ls) (slot : Option V) (previous : V) :
    carry previous (route ls (.next (some name) slot)) = none ∧
      discharge previous (route ls (.next (some name) slot)) =
        .next (some name) (some (slot.getD previous)) := by
  rw [route,ite_eq_right (fun h => outside (receives_iff.mp h))]
  cases slot <;> exact ⟨rfl,rfl⟩

theorem leaves {ls : List String} (name : String) (slot : Option V) (previous : V) :
    carry previous (route ls (.stop (some name) slot)) = none ∧
      discharge previous (route ls (.stop (some name) slot)) =
        .stop (some name) (some (slot.getD previous)) := by
  cases slot <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.TryLoop
