import FlowTypedFillBytes
import Test262TypedSpeciesIdentityMemory

/-! Check length and read the returned typed view, one element at a
time, from the bytes that survived construction and writing. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesIdentityComposition
open TypedSpeciesIdentity
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Flow.Linear (machine expansion effect require)
variable {w : Witness} {le : Bool} {s t : Bytes} {xs ys : Column}

def checkCells (w : Witness) (le : Bool) (i : Nat) : Column → Flow.Linear.Code Bytes Unit
  | [] => .done ()
  | x :: rest => .read fun image =>
      require ((Snapshot.mk w le image).value i = .primitive x) (checkCells w le (i+1) rest)

theorem cells_iff {offset : Nat} :
    Flow.Runs machine (checkCells w le offset xs) s () t ↔
    (∀ i x, atIndex xs i = some x →
      (Snapshot.mk w le s).value (offset+i) = .primitive x) ∧ s = t := by
  induction xs generalizing offset with
  | nil =>
    rw [checkCells,Flow.Runs.done_iff]
    exact ⟨fun ⟨_,eq⟩ => ⟨fun _ _ miss => (by cases miss),eq⟩,fun ⟨_,eq⟩ => ⟨rfl,eq⟩⟩
  | cons x xs ih =>
    rw [checkCells,Flow.Runs.read_iff,Flow.Linear.require_iff,ih]
    constructor
    · rintro ⟨first,next,eq⟩
      refine ⟨?_,eq⟩
      intro i y found
      cases i with
      | zero => cases found; exact first
      | succ i =>
        rw [← Nat.add_assoc, Nat.add_right_comm]
        exact next i y found
    · rintro ⟨all,eq⟩
      refine ⟨all 0 _ rfl,?_,eq⟩
      intro i y found
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact all (i+1) y found

def inspect (w : Witness) (le : Bool) (xs : Column) : Flow.Linear.Code Bytes Unit :=
  require (w.length = some xs.length) (checkCells w le 0 xs)

theorem inspect_iff :
    Flow.Runs machine (inspect w le xs) s () t ↔ Observed w le s xs ∧ s = t := by
  rw [inspect,Flow.Linear.require_iff,cells_iff]
  constructor
  · rintro ⟨size,read,eq⟩
    exact ⟨⟨size,fun i x hit => by rw [← Nat.zero_add i]; exact read i x hit⟩,eq⟩
  · rintro ⟨⟨size,read⟩,eq⟩
    exact ⟨size,fun i x hit => by rw [Nat.zero_add]; exact read i x hit,eq⟩

theorem observed (same : TypedFill.Same s t) (check : Observed w le t xs) :
    Observed w le s xs :=
  ⟨check.1,fun i x hit => (TypedFill.same_value same _ _ i).trans (check.2 i x hit)⟩

end JsProof.Test262.TypedSpeciesIdentityComposition
