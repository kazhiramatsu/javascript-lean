import ObjectArrayJoin

/-!
ECMA-262 (2025) §§23.1.3.18 and 23.2.3.18. Match two independently
defined read paths to the same sequence of text fragments. This lemma
only covers normal, heap-preserving reads. Each append is checked
against the limit on the length of a string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.ArrayJoin
open Values

def item {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => item xs i

variable {S : Type} {ops : Ops S} {h : Heap S} {id k n : Nat} {units : List Text}
  {part sep acc : Text}

def Aligned (ops : Ops S) (h : Heap S) (id k : Nat) (units : List Text) :=
  ∀ j x, item units j = some x →
    read ops h id (k+j) = some (.normal x,h) ∧ x.length ≤ 128

theorem Aligned.tail (good : Aligned ops h id k (part::units)) :
    Aligned ops h id (k+1) units := by
  intro j x atJ
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact good (j+1) x atJ

theorem Aligned.visits (good : Aligned ops h id k units)
    (size : n = k + units.length) (small : sep.length ≤ 128)
    (room : acc.length + 256 * units.length ≤ 9007199254740991) :
    Visits ops ⟨id,n,sep⟩ h k acc (.normal (render sep k acc units),h) units.length := by
  induction units generalizing k acc with
  | nil => exact .done (Nat.not_lt.mpr (Nat.le_of_eq size))
  | cons part units ih =>
    let head := if k = 0 then acc else acc ++ sep
    obtain ⟨got,width⟩ := good 0 part rfl
    change read ops h id k = _ at got
    rw [List.length_cons] at room size
    rw [Nat.mul_succ,Nat.add_comm (_*_) 256,← Nat.add_assoc] at room
    have high := Nat.le_trans (Nat.le_add_right _ _) room
    have fits : acc.length + sep.length ≤ 9007199254740991 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_trans small (show 128 ≤ 256 by decide)) _) high
    have prepare : lead ⟨id,n,sep⟩ k acc = some head := by
      cases k with
      | zero => rfl
      | succ j => exact ite_eq_left fits
    have wide : head.length ≤ acc.length + 128 := by
      unfold head
      split
      · exact Nat.le_add_right _ _
      · rw [List.length_append];exact Nat.add_le_add_left small _
    have step : head.length + part.length ≤ acc.length + 256 := by
      have result := Nat.add_le_add wide width
      rw [Nat.add_assoc] at result
      exact result
    have bound := Nat.le_trans step high
    have appendOk : append head part = some (head ++ part) := ite_eq_left bound
    have advanceOk := advance_iff.mpr ⟨head,part,prepare,got,appendOk⟩
    have next : n = k + 1 + units.length := by rw [size,Nat.add_assoc,Nat.add_comm 1]
    have capacity : (head ++ part).length + 256 * units.length ≤ 9007199254740991 := by
      rw [List.length_append]
      exact Nat.le_trans (Nat.add_le_add_right step _) room
    exact .more (show k < n by rw [next];exact Nat.le_add_right _ _) advanceOk (ih good.tail next capacity)

theorem Aligned.begin (good : Aligned ops h id 0 units)
    (small : sep.length ≤ 128) (count : units.length ≤ 10) :
    Visits ops ⟨id,units.length,sep⟩ h 0 [] (.normal (render sep 0 [] units),h) units.length :=
  good.visits (Nat.zero_add _).symm small (by
    rw [List.length_nil,Nat.zero_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ count) (by decide))

end JsProof.Objects.ArrayJoin
