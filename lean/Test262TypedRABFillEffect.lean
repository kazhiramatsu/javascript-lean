import Test262TypedRABFillRead
import Test262TypedRangeRealm
import Test262BigIntConversionCast

/-!
Account for the earlier BigInt() constructor call in the helper's
BigInt branch. On that path a value hook runs before validation, while
a start or end hook remains in the method's conversion phase.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFill
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block Resize)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image extent)
open IteratorStable (empty)
open IteratorSearch (Edit argument start update)
open TypedArrays.Ranges (Request Runs prepare runs_iff)
open IteratorResizeCallback (State Memory)
open Conversion.Exotic (Converts)
open IteratorResizeCallback (shape)
open TypedArrays.Ranges (Ops)

def bigBranch (e : Element) (derived : Bool) : Option Bool := do
  let world := shape e derived
  let .object i ← world.read "BigInt64Array" | none
  if ← world.instanceTest (.object 7) i then return true
  let .object j ← world.read "BigUint64Array" | none
  world.instanceTest (.object 7) j

set_option maxHeartbeats 800000 in
theorem branch (e : Element) (derived : Bool) :
    bigBranch e derived = some (format e).big := by
  cases e <;> cases derived <;> rfl

def fixed : Region := ⟨0,some 4⟩
def tracking : Region := ⟨0,none⟩

def operations (view : Region) (n : Nat) (a : Edit) (big : Bool) : Ops State :=
  TypedRange.operations
    (fun h => view.length (if h.extra.resized then a.size else n)) a.methods big

namespace Scenario

def change (r : Scenario) : Edit :=
  let n := match r.slot with
    | .value => r.value
    | .first => r.first
    | .last => r.last
  ⟨r.size,.ofNat n⟩

def arg (r : Scenario) (s : Slot) (n : Nat) : V :=
  if r.slot = s then .object argument else num n

def request (r : Scenario) (big : Bool) : Request :=
  .fill (if big then .primitive (.big r.value) else r.arg .value r.value)
    (r.arg .first r.first) (r.arg .last r.last)

def early (r : Scenario) (big : Bool) : Bool := big && decide (r.slot = .value)

def before (r : Scenario) (big : Bool) : Memory :=
  if r.early big then update start else start

def ops (r : Scenario) := operations fixed 4 r.change

def Converted (r : Scenario) (big : Bool) :=
  if big then
    Converts r.change.methods Symbols.Constant.toPrimitive.id start (some .number)
      (r.arg .value r.value) (.normal (num r.value),r.before true) ∧
    BigIntConversion.Called (num r.value) (.value r.value)
  else r.before false = start

theorem converted (r : Scenario) (big : Bool)
    (val : BigIntConversion.number (.ofNat r.value) = .value r.value) : r.Converted big := by
  cases big
  · rfl
  · refine ⟨?_,.whole (BigIntConversion.exact_iff.mp val)⟩
    cases r with
    | mk s n x a b =>
      cases s
      · exact IteratorSearch.valueOf ⟨n,.ofNat x⟩
      · rfl
      · rfl

def fails (r : Scenario) (big : Bool) : Bool :=
  match prepare (r.ops big) (r.before big) (r.request big) with
  | some (.typeError,h) => h.extra.resized
  | _ => false

def check (r : Scenario) :=
  decide (r.size < 4) &&
  decide (BigIntConversion.number (.ofNat r.value) = .value r.value) &&
  r.fails false && r.fails true

structure Rejected (r : Scenario) (big : Bool) : Prop where
  beforeCall : r.Converted big
  earlyInvalid : r.early big = true →
    (r.ops big).check (r.before big) = none ∧
    Runs (r.ops big) (r.before big) (r.request big) (.typeError,r.before big)
  lateInvalid : r.early big = false →
    (r.ops big).check (r.before big) = some 4 ∧
    ∃ h, TypedArrays.Ranges.Converts (r.ops big) 4 (r.before big) (r.request big)
      (.typeError,h) ∧ h.extra.resized = true
  outcome : ∃ h, Runs (r.ops big) (r.before big) (r.request big) (.typeError,h) ∧
    h.extra.resized = true

theorem short {r : Scenario} (ok : r.check = true) : r.size < 4 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem rejected {r : Scenario} (ok : r.check = true) (big : Bool) : r.Rejected big := by
  obtain ⟨ab,yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,no⟩ := Bool.and_eq_true_iff.mp ab
  obtain ⟨_,valid⟩ := Bool.and_eq_true_iff.mp a
  have err : r.fails big = true := by cases big <;> assumption
  unfold fails at err
  cases ran : prepare (r.ops big) (r.before big) (r.request big) with
  | none => rw [ran] at err;cases err
  | some res =>
    rcases res with ⟨out,h⟩
    rw [ran] at err
    cases out with
    | throwValue | normal => cases err
    | typeError =>
      have run := runs_iff.mp ran
      refine ⟨converted r _ (of_decide_eq_true valid),?_,?_,⟨h,run,err⟩⟩
      · intro earlyRun
        have gone : (r.ops big).check (r.before big) = none := by
          rw [before,ite_eq_left earlyRun]
          change fixed.length r.size = none
          rw [Region.length,ite_eq_right (show ¬fixed.endPos ≤ r.size from Nat.not_le_of_gt (short ok))]
        exact ⟨gone,.invalid gone⟩
      · intro lateRun
        have live : (r.ops big).check (r.before big) = some 4 := by
          rw [before,lateRun]
          rfl
        refine ⟨live,h,?_,err⟩
        rw [prepare,live] at ran
        exact TypedArrays.Ranges.converts_iff.mp ran

end Scenario
end JsProof.Test262.TypedRABFill
