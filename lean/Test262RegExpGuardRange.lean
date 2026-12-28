import Test262RegExpGuardField

/-! A bounded inclusive for-loop over capture positions. The Number
guard agrees with the exact integer comparison, including the final
false test one past the last element. The successful route visits every
position in the requested interval without running a throw statement. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuard
open Objects
open Values (Number Text)
open RegExpCore (AnswerId)
open StringScripts (World)

def within (i stop : Nat) := (Number.ofNat i).le (.ofNat stop)

def loop (h : World) (a : AnswerId) (s : Text) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => skip h a i s && loop h a s (i+1) n

inductive Visited (h : World) (a : AnswerId) (s : Text) (stop : Nat) : Nat → Prop where
  | done : within (stop+1) stop = false → Visited h a s stop (stop+1)
  | next : within i stop = true → Skipped h a i s →
      Visited h a s stop (i+1) → Visited h a s stop i

theorem visited (bound : stop+1 ≤ 2^53) (size : i+n = stop+1)
    (ok : loop h a s i n = true) : Visited h a s stop i := by
  have small : stop ≤ 2^53 := Nat.le_trans (Nat.le_succ _) bound
  induction n generalizing i with
  | zero =>
    have last : i = stop+1 := size
    subst i
    exact .done (by rw [within,Number.natural_le bound small,decide_eq_false (Nat.not_succ_le_self _)])
  | succ n ih =>
    have count : i+n = stop := Nat.succ.inj size
    have lt : i ≤ stop := count ▸ Nat.le_add_right i n
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    refine .next ?_ (skipped one) (ih ?_ rest)
    · rw [within,Number.natural_le (Nat.le_trans lt small) small,decide_eq_true lt]
    · rw [Nat.succ_add,count]

theorem every (proof : Visited h a s stop i) (lo : i ≤ k) (hi : k ≤ stop) :
    Skipped h a k s := by
  induction proof with
  | done => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans lo hi))
  | @next j _ one _ ih =>
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => subst j;exact one
    | inr lt => exact ih lt

inductive Probe where
  | entry (index : Nat) (expected : Text)
  | interval (first stop : Nat) (expected : Text)
  deriving Lean.ToExpr, Repr

def probe (h : World) (a : AnswerId) : Probe → Bool
  | .entry n s => skip h a n s
  | .interval i j s => decide (i ≤ j ∧ j < 1024) && loop h a s i ((j+1)-i)

inductive Checked (h : World) (a : AnswerId) : Probe → Prop where
  | entry : Skipped h a n s → Checked h a (.entry n s)
  | interval : i ≤ j → j < 1024 → Visited h a s j i → Checked h a (.interval i j s)

theorem checked (ok : probe h a p = true) : Checked h a p := by
  cases p with
  | entry => exact .entry (skipped ok)
  | interval first stop s =>
    obtain ⟨limits,done⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lo,hi⟩ := of_decide_eq_true limits
    exact .interval lo hi (visited (Nat.le_trans hi (by decide))
      (Nat.add_sub_of_le (Nat.le_trans lo (Nat.le_succ _))) done)

end JsProof.Test262.RegExpGuard
