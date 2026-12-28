import Test262RegExpUnicodeLoopGuards

/-! Inclusive index loops on exact binary64 Numbers. Each iteration
computes its one-unit string, short-circuits the helper calls and
optionally enters the ordinary RegExp constructor. A successful
assertion then advances to the next exact Number. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpUnicodeLoop
open Values (Text Number)
open StringScripts (World)
open Objects.RegExpFault (Input)
open Objects.Strings.Series (Singleton single Sum addition)
open RegExpUnicodeError (Extends Step step checkOne preserved)

structure Body where
  low : Nat
  high : Nat
  guards : List Test
  before : Text
  after : Text
  deriving Lean.ToExpr, Repr

def Body.request (b : Body) (n : Nat) : Input :=
  ⟨b.before ++ [n] ++ b.after,some [117]⟩

def Body.scan (b : Body) (n : Nat) : Nat → Bool
  | 0 => true
  | count+1 =>
    if enter [n] b.guards then checkOne (b.request n) && b.scan (n+1) count
    else b.scan (n+1) count

def Body.check (b : Body) :=
  decide (b.low ≤ b.high ∧ b.high < 128) && b.scan b.low (b.high+1-b.low)

structure Increment (b : Body) (n : Nat) : Prop where
  before : (Number.ofNat n).le (.ofNat b.high) = true
  character : Singleton n
  after : Sum n 1

inductive Iterates (b : Body) : World → Nat → World → Prop where
  | stop : n = b.high+1 → (Number.ofNat n).le (.ofNat b.high) = false → Iterates b h n h
  | skip : Increment b n → Guard [n] b.guards false → Iterates b h (n+1) u → Iterates b h n u
  | check : Increment b n → Guard [n] b.guards true → Step h (b.request n) →
      Iterates b (RegExpUnicodeError.next h).2 (n+1) u → Iterates b h n u

theorem increment {b : Body} (high : b.high < 128) (le : n ≤ b.high) : Increment b n := by
  have room : n < 65536 := Nat.lt_trans (Nat.lt_of_le_of_lt le high) (by decide)
  refine ⟨?_,single room,addition room⟩
  rw [Number.natural_le (Nat.le_trans le (Nat.le_trans (Nat.le_of_lt high) (by decide)))
    (Nat.le_trans (Nat.le_of_lt high) (by decide)),decide_eq_true le]

theorem iterated {b : Body} (known : Extends h) (high : b.high < 128)
    (length : n+count = b.high+1) (ok : b.scan n count = true) :
    ∃ u, Iterates b h n u ∧ Extends u := by
  induction count generalizing n h with
  | zero =>
    have eq : n = b.high+1 := length
    refine ⟨h,.stop eq ?_,known⟩
    rw [eq,Number.natural_le (Nat.le_trans high (by decide))
      (Nat.le_trans (Nat.le_of_lt high) (by decide)),decide_eq_false (Nat.not_succ_le_self _)]
  | succ count ih =>
    have le : n ≤ b.high := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.succ.inj length))
    have inc := increment high le
    have tail : n+1+count = b.high+1 := by rw [Nat.succ_add,← Nat.add_succ,length]
    have path := guarded [n] b.guards
    rw [Body.scan] at ok
    split at ok
    next yes =>
      rw [yes] at path
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u,many,later⟩ := ih (preserved known) tail rest
      exact ⟨u,.check inc path (step known first) many,later⟩
    next no =>
      rw [Bool.eq_false_iff.mpr no] at path
      obtain ⟨u,many,later⟩ := ih known tail ok
      exact ⟨u,.skip inc path many,later⟩

theorem looped {b : Body} (known : Extends h) (ok : b.check = true) :
    ∃ u, Iterates b h b.low u ∧ Extends u := by
  obtain ⟨bound,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨le,high⟩ := of_decide_eq_true bound
  exact iterated known high (Nat.add_sub_of_le (Nat.le_succ_of_le le)) all

end JsProof.Test262.RegExpUnicodeLoop
