import Test262Reflexivity
import Test262StringPointBulkArray

/-! One empirical Number input is isolated. The subsequent arithmetic,
all loop tests and the final decrement below zero are exact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open Arrays (maxLength lengthOf lengthDesc writeElement)
open Arrays.DenseForIn (extend empty)
open JsProof.Test262.Compound.ArithmeticNumber (product quotient sum)

def count := 49152
def initialValue (engine : Engine) : Option Number := do
  let p := engine (.ofNat 2) (.ofNat 15)
  quotient (← product p (.ofNat 3)) (.ofNat 2)

theorem started (exact : ExactAt engine 2 15) :
    Inputs 2 15 ∧ initialValue engine = some (.ofNat count) := by
  refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
  rw [initialValue,exact]
  kernel_rfl

/-- The predecessor is exactly one unit less in binary64, with an
exact positive-zero result for the cancellation down from one. -/
def Continues (before after : Number) :=
  ∃ m, before.finiteUnits = some (false,m + 2^1074) ∧
    after.finiteUnits = some (false,m) ∧ (Number.ofNat 0).le after = true

theorem decrement (small : n+1 ≤ Arrays.maxLength) :
    Continues (.ofNat (n+1)) (.ofNat n) := by
  have bound : n+1 ≤ 2^53 := Nat.le_trans small (by decide)
  have pre := Nat.le_trans (Nat.le_succ n) bound
  refine ⟨n*2^1074,?_,Number.natural_exact pre,?_⟩
  · rw [Number.natural_exact bound,Nat.succ_mul]
  · rw [Number.natural_le (by decide) pre]
    exact decide_eq_true (Nat.zero_le _)

def negativeOne := (Number.ofNat 1).negate

theorem past_zero : sum (.ofNat 0) negativeOne = some negativeOne := by kernel_rfl

inductive Loop (v : Objects.Value) : Number → Object → Nat → Object → Prop where
  | done : sum x negativeOne = some negativeOne → (Number.ofNat 0).le negativeOne = false →
      Loop v x o 0 o
  | next : Continues x y → lengthOf o = some (k,true) → k < maxLength →
      writeElement o k true (indexKey k) v = (true,p) →
      (∀ (h : World) i proto, h.node i = some p →
        Arrays.SetLength.Applied StringCalls.ops proto i (assignment (k+1)) h (.normal true,h)) →
      Loop v y p n t → Loop v x o (n+1) t

theorem iterations {v : Objects.Value} (ready : Full v o k) (room : k+n ≤ maxLength) :
    ∃ t, Loop v (.ofNat n) o n t ∧ Full v t (k+n) := by
  induction n generalizing o k with
  | zero => exact ⟨o,.done past_zero rfl,ready⟩
  | succ n ih =>
    have feasible := Nat.le_trans (Nat.le_add_left (n+1) k) room
    rw [← Nat.add_assoc,Nat.add_right_comm] at room ⊢
    have cap := Nat.le_trans (Nat.le_add_right (k+1) n) room
    have pushed := ready.add cap
    obtain ⟨t,run,result⟩ := ih pushed room
    exact ⟨t,.next (decrement feasible) ready.dense.size cap (ready.dense.write cap v)
      (fun _ _ proto node => pushed.written cap node proto) run,result⟩

theorem filled (v : Objects.Value) (bound : n ≤ maxLength) :
    ∃ t, Loop v (.ofNat n) empty n t ∧ Full v t n := by
  have limit : 0+n ≤ maxLength := by rw [Nat.zero_add];exact bound
  obtain ⟨t,run,post⟩ := iterations (start v) limit
  rw [Nat.zero_add] at post
  exact ⟨t,run,post⟩

end JsProof.Test262.StringPointBulk
