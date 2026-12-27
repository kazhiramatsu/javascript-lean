import ObjectTypedArray
import Test262ByteConversionBig

/-! The order of IsValidIntegerIndex decisions is observable in this
diagnostic result. No length or byte lookup is needed on detachment,
nonintegral Numbers, negative values or negative zero. The byte span
bound also covers tracking views and a partial trailing element. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 6000

namespace JsProof.Test262.TypedArrayIndex
open Objects TypedArrays
open Values (Number)

inductive Location where
  | detached | nonIntegral | negative | minusZero | outside | pastEnd
  | hit (i : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

def locate (w : Witness) (n : Number) : Location :=
  match w.capacity with
  | .detached => .detached
  | .live _ =>
    match ByteConversions.integer (.number n) with
    | none => .nonIntegral
    | some (.negSucc _) => .negative
    | some (.ofNat i) =>
      if n = .negZero then .minusZero
      else match w.length with
        | none => .outside
        | some count => if i < count then .hit i else .pastEnd

theorem detached (id : ObjectId) (v : View) (n : Number) :
    locate ⟨id,v,.detached⟩ n = .detached := rfl

theorem nonIntegral {n : Number} (no : NumberOps.isInteger (.number n) = false)
    (id : ObjectId) (v : View) (capacity : Nat) :
    locate ⟨id,v,.live capacity⟩ n = .nonIntegral := by
  rw [locate,ByteConversions.absent_iff.mpr no]

theorem negative_zero (id : ObjectId) (v : View) (capacity : Nat) :
    locate ⟨id,v,.live capacity⟩ .negZero = .minusZero := rfl

structure Valid (w : Witness) (n : Number) (i : Nat) : Prop where
  exact : NumberOps.Exact (.number n) (Int.ofNat i)
  sign : n ≠ .negZero
  bound : ∃ len, w.length = some len ∧ i < len

variable {w : Witness} {n : Number} {i : Nat}

theorem Valid.run (ok : Valid w n i) : locate w n = .hit i := by
  obtain ⟨number,sign,_,length,bound⟩ := ok
  rw [locate]
  cases live : w.capacity with
  | detached => rw [Witness.length,live] at length;cases length
  | live =>
    rw [ByteConversions.integer_iff.mpr number]
    dsimp only
    rw [ite_eq_right sign,length]
    dsimp only
    rw [ite_eq_left bound]

theorem valid_iff : locate w n = .hit i ↔ Valid w n i := by
  refine ⟨?_,Valid.run⟩
  intro ok
  rw [locate] at ok
  cases live : w.capacity with
  | detached => rw [live] at ok;cases ok
  | live =>
    rw [live] at ok
    cases value : ByteConversions.integer (.number n) with
    | none => rw [value] at ok;cases ok
    | some z =>
      rw [value] at ok
      cases z with
      | negSucc => cases ok
      | ofNat j =>
        dsimp only at ok
        by_cases minus : n = .negZero
        · rw [ite_eq_left minus] at ok;cases ok
        rw [ite_eq_right minus] at ok
        cases length : w.length with
        | none => rw [length] at ok;cases ok
        | some size =>
          rw [length] at ok
          dsimp only at ok
          by_cases inside : j < size
          · rw [ite_eq_left inside] at ok
            cases ok
            exact ⟨ByteConversions.integer_iff.mp value,minus,size,length,inside⟩
          · rw [ite_eq_right inside] at ok;cases ok

theorem Valid.fits (ok : Valid w n i) :
    ∃ capacity, w.capacity = .live capacity ∧ w.view.Fits capacity ∧
      w.view.offset + (i+1)*w.view.element.bytes ≤ capacity := by
  have ⟨count,length,less⟩ := ok.bound
  cases w with
  | mk id view cap =>
    cases cap with
    | detached => cases length
    | live size =>
      have inside : view.Fits size := by
        apply (live_iff (i := id)).mp
        cases state : (Witness.mk id view (.live size)).outOfBounds with
        | false => rfl
        | true =>
          rw [(out_of_bounds state).1] at length
          cases length
      have bounded := bytes_in_bounds (i := id) inside
      rw [Witness.byteLength,length] at bounded
      exact ⟨size,rfl,inside,Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ less) _) bounded⟩

end JsProof.Test262.TypedArrayIndex
