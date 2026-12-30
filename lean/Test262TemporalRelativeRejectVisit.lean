import Test262TemporalRelativeRejectInvoke

/-!
Every rejected option gets its own error. The next attempt starts on the
resulting heap without dropping the array or either duration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeReject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.RelativeReject (Form fails Denied dispatch)
open TemporalInvalid (Realm Site Live Row Caught)
open TemporalRound (Point Held Created)
open TemporalPrecision (Pristine Bag)
open GeneratorMeta (V key ascii guarded unpack)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {a : Action} {x : Text} {strict : Bool}

open TemporalInvalid (Built Dense Loaded Unpack)
open IntrinsicOwn (Reads)
open Assign (lengthKey)
variable {rows : List Row} {index : Nat}

/-- Both closed loop forms traverse a dense unmodified array. Each pair
is destructured using its own length and indexed reads. -/
inductive Visit (strict : Bool) (r : Realm) (fn : ObjectId) (a : Action)
    (i j arr : ObjectId) : World S → Nat → List Row → World S → Prop where
  | done {w n} : Visit strict r fn a i j arr w n [] w
  | step {w t z n row rest y} :
      Reads w.heap arr (Assign.indexKey n) y → Unpack w row y →
      row.shape = some true → Call strict r fn a i j row.arg w t →
      Visit strict r fn a i j arr t (n+1) rest z →
      Visit strict r fn a i j arr w n (row::rest) z

theorem visit (strict : Bool) (home : Home r fn a w) (pair : Operands r w i j)
    (ok : a.checked = true) (dense : ∀ v, w.extendsHeap v → Loaded v k index rows)
    (good : rows.all (rowOK a) = true) :
    ∃ z, Visit strict r fn a i j k w index rows z ∧ w.extendsHeap z := by
  induction rows generalizing w index with
  | nil => exact ⟨w,.done,World.unchanged _⟩
  | cons row tail ih =>
    rw [List.all_cons,Bool.and_eq_true,rowOK,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨t,first,wt⟩ := call strict home pair ok good.1.2
    have later : ∀ y, t.extendsHeap y → Loaded y k (index+1) tail := by
      intro y ty
      cases dense y (World.append wt ty) with
      | cons _ _ rest => exact rest
    obtain ⟨z,after,tz⟩ := ih (home.keep wt) (pair.more wt) later good.2
    cases dense w (World.unchanged _) with
    | cons hit value _ => exact ⟨_,.step hit value good.1.1 first after,World.append wt tz⟩

def Source.Runs (src : Source) (strict : Bool) (r : Realm) (fn : ObjectId) (a : Action)
    (i j : ObjectId) (w t : World S) : Prop :=
  match src with
  | .single s => Call strict r fn a i j s w t
  | .pairs _ xs => xs.isEmpty = false ∧ ∃ arr v,
    Built r w xs arr v ∧ Reads v.heap arr lengthKey (.primitive (.number (.ofNat xs.length))) ∧
      Visit strict r fn a i j arr v 0 xs t

theorem execute {src : Source} (strict : Bool) (home : Home r fn a w)
    (pair : Operands r w i j) (ok : a.checked = true) (good : src.checked a = true) :
    ∃ z, src.Runs strict r fn a i j w z ∧ w.extendsHeap z := by
  cases src with
  | single s => exact call strict home pair ok good
  | pairs _ xs =>
    simp only [Source.checked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at good
    obtain ⟨arr,t,built,dense,wt⟩ := TemporalInvalid.build (xs := xs) r w good.1.2
    obtain ⟨z,run,tz⟩ := visit strict (home.keep wt) (pair.more wt) ok
      (fun v tv => (dense v tv).2) good.2
    exact ⟨_,⟨good.1.1,arr,t,built,(dense _ (World.unchanged t)).1,run⟩,World.append wt tz⟩

end JsProof.Test262.TemporalRelativeReject
