import Test262TypedPowerLimitNumbers
import Test262TypedPowerLimitSource

/-!
The direct-constructor branch never materializes a large array. Its
pass criterion is necessary and sufficient under the exact power
assumption. A one-byte element type needs an unsuccessful reservation
at the cap. Every other width is rejected before the resource check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedPowerLimit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word number Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises)
open ByteConversions (Column)
open Objects.Compound.Power (Engine Inputs ExactAt)
open ArraySearch (toLength truncate limit)
set_option exponentiation.threshold 4096

open TypedArrays.Reserve (gate Reserved Decision range_iff)
namespace ArrayLike

def roster (big half : Bool) := (if big then Family.big else Family.numeric).elements half

-- Resource observations belong to individual calls, rather than a
-- fixed global maximum supported by every constructor.
abbrev Available := Element → Bool

def Denied (big : Bool) (a : Available) :=
  big = false → ∀ e : Element, e.bytes = 1 → a e = false

def Caught (engine : Engine) (a : Available) (e : Element) :=
  ∃ n d, Opened e (answer engine) n ∧ Reserved e n (a e) d ∧ d.rangeError = true

def All (engine : Engine) (big : Bool) (a : Available) :=
  ∀ half, Visits (Caught engine a) (roster big half)

variable {engine : Engine} {big : Bool} {a : Available} {e : Element}

theorem reached (exactAt : ExactAt engine 2 53) (e : Element) :
    Opened e (answer engine) limit := by
  have h : answer engine = target := exactAt
  have run := opened e target
  rw [clamped] at run
  rw [h]
  exact run

theorem caught_iff (exactAt : ExactAt engine 2 53) :
    Caught engine a e ↔ limit < limit*e.bytes ∨ a e = false := by
  rw [← range_iff]
  constructor
  · rintro ⟨n,d,first,allocated,err⟩
    have eq : n = limit := first.clamped.trans
      ((congrArg (fun v => toLength (truncate v)) (show answer engine = target from exactAt)).trans clamped)
    subst n
    rw [TypedArrays.Reserve.gate_iff.mpr allocated]
    exact err
  · intro err
    exact ⟨_,_,reached exactAt e,TypedArrays.Reserve.gate_iff.mp rfl,err⟩

theorem one_selected (byteSize : e.bytes = 1) :
    e ∈ roster false true := by
  exact (Family.numeric.admitted e true).mpr
    ⟨(by cases e <;> first | rfl | cases byteSize),.inl rfl⟩

theorem needed (exactAt : ExactAt engine 2 53) (done : All engine big a) :
    Denied big a := by
  intro regular x width
  subst big
  have selected := TypedArrayFamily.visits_iff.mp (done true) x (one_selected width)
  have h := (caught_iff exactAt).mp selected
  rw [width,Nat.mul_one] at h
  exact h.resolve_left (Nat.lt_irrefl _)

theorem enough (exactAt : ExactAt engine 2 53) (ok : Denied big a) :
    All engine big a := by
  intro half
  apply TypedArrayFamily.visits_iff.mpr
  intro x hit
  apply (caught_iff exactAt).mpr
  by_cases one : x.bytes = 1
  · apply Or.inr
    apply ok _ x one
    cases big with
    | false => rfl
    | true =>
      have b := ((Family.big.admitted x half).mp hit).1
      cases x <;> first | (solve | cases b) | cases one
  · have large := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_ne
      (show 1 ≤ x.bytes from x.positive) (Ne.symm one)) (show 0 < limit by decide)
    rw [Nat.mul_one] at large
    exact .inl large

theorem all_iff (exactAt : ExactAt engine 2 53) :
    All engine big a ↔ Denied big a := ⟨needed exactAt,enough exactAt⟩

theorem big_resource_independent (exactAt : ExactAt engine 2 53) (a : Available) :
    All engine true a := enough exactAt (fun bad => by cases bad)

theorem resource_control (exactAt : ExactAt engine 2 53) (a : Available)
    (possible : a .uint8 = true) : ¬ All engine false a := by
  intro done
  have bad := needed exactAt done rfl .uint8 rfl
  rw [possible] at bad
  cases bad

end ArrayLike
end JsProof.Test262.TypedPowerLimit
