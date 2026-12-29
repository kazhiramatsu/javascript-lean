import Test262TypedArrayWriteSet
import Test262TypedSpeciesDestinationViews
import Test262TypedSearchKey

/-!
The SortIndexedProperties list may have any permutation. Every collected
element has already been decoded from the initial zero-filled storage.
Writing those primitive elements to the same detached target is a successful
no-op. Conversion (ToNumber) is still performed for every put.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)

open TypedArrayWrite (Layout State Primitive)
open TypedSpeciesDestination (zero)

theorem numeric {e : Element} (ok : Family.numeric.contains e = true) :
    zero e = .number .posZero ∧ TypedArrayWrite.isBig e = false := by
  cases e <;> first | exact ⟨rfl,rfl⟩ | cases ok

variable {S : Type} {c : Layout} {s : State S}

inductive Puts (hook : Primitive S) (fn : Calls S) (c : Layout) (s : State S) :
    Nat → Column → Prop where
  | done : Puts hook fn c s i []
  | success :
      TypedArrayWrite.setIndexed hook fn c s (Assign.indexKey i) (.primitive x) (.object c.id) =
        some (.normal true,s) →
      Puts hook fn c s (i+1) xs → Puts hook fn c s i (x :: xs)

theorem ignored (off : s.capacity = .detached) (ok : Family.numeric.contains c.view.element = true)
    (hook : Primitive S) (fn : Calls S) {i : Nat} {xs : Column}
    (small : i + xs.length ≤ 10)
    (cells : ∀ x ∈ xs, x = zero c.view.element) : Puts hook fn c s i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons x xs ih =>
    have next : i+1+xs.length ≤ 10 := by
      rw [Nat.add_assoc,Nat.add_comm 1 xs.length]
      exact small
    have inside : i < 10 := Nat.le_trans (Nat.le_add_right _ _) next
    refine .success (TypedArrayWrite.indexed_iff.mpr
      ⟨_,(TypedSearch.key_proof inside).canonical,.same rfl ?_⟩)
      (ih next (fun y mem => cells y (.tail _ mem)))
    apply TypedArrayWrite.after_detach (d:=.number .posZero) _ off
    refine .scalar (d:=x) rfl ?_
    rw [cells x (.head _),(numeric ok).1,(numeric ok).2]
    rfl

theorem repeated {xs : Column} {n : Nat} {d : Datum} (eq : xs.Perm (List.replicate n d)) :
    ∀ x ∈ xs, x = d := by
  intro x found
  have mem := eq.mem_iff.mp found
  clear eq found
  induction n with
  | zero => cases mem
  | succ n ih =>
    rw [List.replicate_succ] at mem
    cases mem with
    | head => rfl
    | tail _ h => exact ih h

theorem writes {n : Nat} (small : n ≤ 10)
    (off : s.capacity = .detached) (ok : Family.numeric.contains c.view.element = true)
    (hook : Primitive S) (fn : Calls S) {xs : Column}
    (perm : xs.Perm (List.replicate n (zero c.view.element))) :
    Puts hook fn c s 0 xs := by
  apply ignored off ok hook fn _ (repeated perm)
  rw [Nat.zero_add,perm.length_eq,List.length_replicate]
  exact small
end JsProof.Test262.TypedSortDetach
