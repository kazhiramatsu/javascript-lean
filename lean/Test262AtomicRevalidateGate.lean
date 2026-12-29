import Test262AtomicCell

/-!
Edition boundary for §25.4.3.4. Published editions 16 and 17 compare only the initial byte. The 2027 draft compares the final byte. A positive answer from the older gate does not authorize this model to access data past the end of a block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRevalidate
open Objects.TypedArrays (Element View Witness)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)
open AtomicCell (Step Call Log)
open TypedArrayResize (format reallocate ZeroBlock)
open TypedArrayStates (bufferId)
open TypedArraySetup (Extent)

inductive Revision where
  | published | draft
  deriving Lean.ToExpr, DecidableEq, Repr

inductive Check where
  | error (e : Fault)
  | proceed
  deriving Lean.ToExpr, DecidableEq, Repr

def gate (r : Revision) (view : View) (atByte bytes : Nat) : Check :=
  if (Witness.mk 0 view (.live bytes)).outOfBounds then .error .typeError
  else
    let last := match r with
      | .published => atByte
      | .draft => atByte + view.element.bytes - 1
    if last ≥ bytes then .error .rangeError else .proceed

theorem last_inside (start width size : Nat) (positive : 0 < width) :
    start + width - 1 < size ↔ start + width ≤ size := by
  change start + width - 1 + 1 ≤ size ↔ _
  rw [Nat.sub_add_cancel (Nat.le_trans positive (Nat.le_add_left _ _))]

variable {v : View} {i n : Nat}

theorem rejected (r : Revision) (outside : ¬ v.Fits n) :
    gate r v i n = .error .typeError := by
  unfold gate
  have out : (Witness.mk 0 v (.live n)).outOfBounds = true := by
    cases a : (Witness.mk 0 v (.live n)).outOfBounds
    · exact (outside (Objects.TypedArrays.live_iff.mp a)).elim
    · rfl
  rw [out]
  rfl

theorem draft_iff : gate .draft v i n = .proceed ↔ v.Fits n ∧ i + v.element.bytes ≤ n := by
  unfold gate
  cases bounds : (Witness.mk 0 v (.live n)).outOfBounds
  · have live := Objects.TypedArrays.live_iff.mp bounds
    rw [ite_eq_right (by decide : ¬ false = true)]
    dsimp only
    constructor
    · intro ok
      split at ok
      next => cases ok
      next small =>
        exact ⟨live,(last_inside i _ n v.element.positive).mp (Nat.lt_of_not_ge small)⟩
    · rintro ⟨_,ok⟩
      exact ite_eq_right (Nat.not_le_of_lt ((last_inside i _ n v.element.positive).mpr ok))
  · exact ⟨(fun bad => by cases bad),
      fun good => (Bool.noConfusion ((Objects.TypedArrays.live_iff.mpr good.1).symm.trans bounds))⟩

theorem published_iff : gate .published v i n = .proceed ↔ v.Fits n ∧ i < n := by
  unfold gate
  cases bounds : (Witness.mk 0 v (.live n)).outOfBounds
  · have live := Objects.TypedArrays.live_iff.mp bounds
    rw [ite_eq_right (by decide : ¬ false = true)]
    dsimp only
    constructor
    · intro ok
      split at ok
      next => cases ok
      next small => exact ⟨live,Nat.lt_of_not_ge small⟩
    · exact fun good => ite_eq_right (Nat.not_le_of_lt good.2)
  · exact ⟨(fun bad => by cases bad),
      fun good => (Bool.noConfusion ((Objects.TypedArrays.live_iff.mpr good.1).symm.trans bounds))⟩

theorem missing_tail (live : v.Fits n) (first : i < n) (partialByte : n < i + v.element.bytes) :
    gate .published v i n = .proceed ∧ gate .draft v i n = .error .rangeError ∧
      ¬ i + v.element.bytes ≤ n := by
  refine ⟨published_iff.mpr ⟨live,first⟩,?_,Nat.not_le_of_lt partialByte⟩
  have valid : (Witness.mk 0 v (.live n)).outOfBounds = false :=
    Objects.TypedArrays.live_iff.mpr live
  rw [gate,valid]
  exact ite_eq_left (Nat.le_sub_one_of_lt partialByte)

theorem unit_width (one : v.element.bytes = 1) :
    gate .published v i n = gate .draft v i n := by
  rw [gate,gate,one]
  rfl

end JsProof.Test262.AtomicRevalidate
