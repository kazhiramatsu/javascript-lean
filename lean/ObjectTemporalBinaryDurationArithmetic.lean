import ObjectTemporalBinaryDurationValidity

/-!
Add or subtract from a zero duration. A RangeError here proves the exact sum fits before balancing and its rounded representation crosses the limit. Formatting combines subsecond slots even if they exceed 2^53.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.BinaryDuration
open Values (Number Text)
open Resolution (field Captured save Saved)
open DurationTime (sum Sum balance largest)

variable {d : Duration} {sub : Bool} {y : Option Duration}

def calculate (sub : Bool) (d : Duration) : Option (Option Duration) := do
  let b ← sum {} sub d
  result b

structure Balances (sub : Bool) (d : Duration) (y : Option Duration) : Prop where
  step : ∃ b, Sum {} sub d b ∧ SlotResult b y

theorem balanced (ok : calculate sub d = some y) : Balances sub d y := by
  obtain ⟨b,step,out⟩ := Exact.next ok
  exact ⟨b,DurationTime.summed step,checked out⟩

theorem Balances.crossed (h : Balances sub d none) :
    ∃ b c, b = balance (min (largest {}) (largest d)) (Rounding.orient sub d.normalized) ∧
      b.normalized.natAbs < 1000000000 * 2^53 ∧ Rounded b c ∧
      1000000000 * 2^53 ≤ c.normalized.natAbs := by
  obtain ⟨b,total,range⟩ := h.step
  cases range with
  | range rd hi =>
    refine ⟨b,_,?_,(Duration.within total.valid).2.2.2,rd,hi⟩
    rw [total.shape,DurationTime.total]
    change balance _ (0 + Rounding.orient sub d.normalized) = _
    rw [Int.zero_add]

theorem Balances.exclusive {x} (a : Balances sub d none) (b : Balances sub d (some x)) :
    False := by
  obtain ⟨_,m,p⟩ := a.step
  obtain ⟨_,n,q⟩ := b.step
  rw [m.unique n] at p
  exact disjoint p q

def format (d : Duration) : Text := Render.durationText .auto (balance 3 d.normalized)

structure Displays (d : Duration) (s : Text) : Prop where
  onlySeconds : smallHead d = true
  exact : (balance 3 d.normalized).normalized = d.normalized
  equal : format d = s

theorem displayed {s} (ok : smallHead d && decide (format d = s)) : Displays d s := by
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,DurationTime.balance_exact _ _,ok.2⟩

end JsProof.Objects.Temporal.BinaryDuration
