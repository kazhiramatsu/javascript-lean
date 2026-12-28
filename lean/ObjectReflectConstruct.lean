import ObjectArgumentList
import ObjectBoundConstruct

/-! ECMA-262 (2025) §28.1.2. The target and optional newTarget must
both support [[Construct]]. Once these checks pass, collect the
arguments in the current heap and pass the resulting list and heap to
the constructor. A failing collection never invokes the constructor. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Reflection.Construct
open FunctionDispatch.Effects
variable {S : Type}

abbrev Enabled (S : Type) := Heap S → ObjectId → Bool

def select (enabled : Enabled S) (h : Heap S) (target : Value) (newTarget : Option Value) :
    Option (ObjectId × ObjectId) := do
  let .object i := target | none
  guard (enabled h i)
  match newTarget with
  | none => return (i,i)
  | some (.object n) =>
    guard (enabled h n)
    return (i,n)
  | _ => none

def run (enabled : Enabled S) (ops : ArraySearch.Ops S) (budget : Nat)
    (build : BoundForward.Build S) (h : Heap S) (target array : Value) (newTarget : Option Value) :
    Option (Outcome S Value) :=
  match select enabled h target newTarget,array with
  | some (i,n),.object j =>
    chain (provide ops budget h j) fun xs t => (build t i xs n).map (Outcome.map Value.object)
  | _,_ => some (.typeError,h)

variable {enabled : Enabled S} {ops : ArraySearch.Ops S} {budget : Nat} {h t : Heap S}
  {i n j : ObjectId} {target array : Value} {newTarget : Option Value} {error : Option Value}

theorem omitted (yes : enabled h i = true) :
    select enabled h (.object i) none = some (i,i) := by
  simp only [select,yes]
  rfl

theorem invalid_target (no : enabled h i = false) (build : BoundForward.Build S) :
    run enabled ops budget build h (.object i) array newTarget = some (.typeError,h) := by
  have bad : select enabled h (.object i) newTarget = none := by
    simp only [select,no]
    rfl
  unfold run
  rw [bad]

theorem invalid_new (yes : enabled h i = true) (no : enabled h n = false)
    (build : BoundForward.Build S) :
    run enabled ops budget build h (.object i) array (some (.object n)) = some (.typeError,h) := by
  have bad : select enabled h (.object i) (some (.object n)) = none := by
    simp only [select,yes]
    change (do guard (enabled h n = true); some (i,n)) = none
    rw [no]
    rfl
  unfold run
  rw [bad]

theorem failed (ok : select enabled h target newTarget = some (i,n))
    (stop : Failed ops h j budget error t) (build : BoundForward.Build S) :
    run enabled ops budget build h target (.object j) newTarget = some (failure error,t) := by
  unfold run
  rw [ok]
  exact chain_bad.mpr (.inl (failed_iff.mpr stop))

theorem collected (ok : select enabled h target newTarget = some (i,n))
    {xs : List Value} (ready : Collected ops h j budget xs t) (build : BoundForward.Build S) :
    run enabled ops budget build h target (.object j) newTarget =
      (build t i xs n).map (Outcome.map Value.object) := by
  unfold run
  rw [ok]
  dsimp only [chain]
  rw [collected_iff.mpr ready]
  rfl

def stop : BoundForward.Build S := fun _ _ _ _ => none

-- The executable test uses stop. Its soundness quantifies over every
-- constructor implementation, including implementations with effects.
theorem independent {out : Outcome S Value}
    (hit : run enabled ops budget stop h target array newTarget = some out)
    (build : BoundForward.Build S) :
    run enabled ops budget build h target array newTarget = some out := by
  unfold run at hit ⊢
  cases eq : select enabled h target newTarget with
  | none => rw [eq] at hit;exact hit
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [eq] at hit
    cases array with
    | primitive | symbol => exact hit
    | object k =>
      dsimp only [chain] at hit ⊢
      obtain ⟨⟨tag,u⟩,read,rest⟩ := Assign.bind_some_iff.mp hit
      refine Assign.bind_some_iff.mpr ⟨_,read,?_⟩
      cases tag with
      | normal => cases rest
      | _ => exact rest

end JsProof.Objects.Reflection.Construct
