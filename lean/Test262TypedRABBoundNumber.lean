import Test262TypedRABBoundRead
import Test262TypedCtorBufferConversion
import Test262TypedGetterObserve

/-!
Certify exact nonnegative intermediate Number values, including the
division before addition. Refuse a nonintegral quotient or a negative
difference rather than silently rounding in Nat or truncating early.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrays.Region (Input Constructed Fault)
open TypedArrayStates (targetId bufferId)
open TypedCtorBuffer (Argument Call State Backing)
open TypedCtorBuffer (start)
open DataViews (toIndex)
abbrev Exact (n : Nat) :=
  (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
  toIndex (.ofNat n) = .ok n

theorem exact {n : Nat} (small : n ≤ ArraySearch.limit) : Exact n :=
  ⟨Number.natural_exact (Nat.le_trans small (by decide)),DataViews.index_natural small⟩

theorem width (e : Element) : Exact e.bytes :=
  exact (by cases e <;> decide)

namespace Form

def value (w : Nat) : Form → Nat
  | .literal n => n
  | .minusWidth n => n-w
  | .quotientPlus n k => n/w+k

def admitted (w : Nat) : Form → Bool
  | .literal n => decide (n ≤ ArraySearch.limit)
  | .minusWidth n => decide (n ≤ ArraySearch.limit ∧ w ≤ n)
  | .quotientPlus n k => decide (n ≤ ArraySearch.limit ∧ n / w * w = n ∧
      n / w + k ≤ ArraySearch.limit)

inductive Denotes (w : Nat) : Form → Nat → Prop where
  | literal : Exact n → Denotes w (.literal n) n
  | subtract : Exact n → Exact w → Exact d → d + w = n → Denotes w (.minusWidth n) d
  | divideAdd : Exact n → Exact w → 0 < w → Exact q → q*w = n → Exact k →
      Exact v → q+k = v → Denotes w (.quotientPlus n k) v

theorem Denotes.result {w f n} (proof : Denotes w f n) : Exact n := by
  cases proof <;> assumption

theorem denotes {e : Element} {f : Form} (ok : f.admitted e.bytes = true) :
    f.Denotes e.bytes (f.value e.bytes) := by
  cases f with
  | literal n => exact .literal (exact (of_decide_eq_true ok))
  | minusWidth n =>
    obtain ⟨small,fit⟩ := of_decide_eq_true ok
    exact .subtract (exact small) (width _) (exact (Nat.le_trans (Nat.sub_le _ _) small))
      (Nat.sub_add_cancel fit)
  | quotientPlus n k =>
    obtain ⟨small,equal,valid⟩ := of_decide_eq_true ok
    exact .divideAdd (exact small) (width _) e.positive
      (exact (Nat.le_trans (Nat.le_add_right _ _) valid)) equal
      (exact (Nat.le_trans (Nat.le_add_left _ _) valid)) (exact valid) rfl

end Form

def Attempt.call (q : Attempt) (w : Nat) : Call :=
  let offset := Argument.number (.ofNat (q.offset.value w))
  match q.count with
  | none => ⟨offset,.missing⟩
  | some f => ⟨offset,.number (.ofNat (f.value w))⟩

def backing (n : Nat) : Backing := ⟨false,.bytes n,true⟩

def live (n : Nat) : State := ⟨.live n,0⟩

def input (q : Attempt) (e : Element) (n : Nat) :=
  (q.call e.bytes).input e (backing n)

theorem offset {q : Attempt} {e : Element} (ok : q.offset.admitted e.bytes = true) (n : Nat) :
    (input q e n).offset (live n) = (.ok (q.offset.value e.bytes),live n) := by
  have cast := (Form.denotes ok).result.2
  unfold input Call.input Attempt.call
  cases q.count <;> exact congrArg (fun x => (x,live n)) cast
end JsProof.Test262.TypedRABBound
