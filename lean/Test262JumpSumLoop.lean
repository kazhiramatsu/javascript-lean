import Test262JumpSumArith
import Test262JumpCatchBody

/-!
Test and strict equality use the binary64 operators. An abrupt branch skips the compound assignment. Only a continuing transfer reaches the for-loop update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpSum
open GeneratorMeta (V num flag strict truth)
open Values (Number)
open TryFlow (empty)
open TryLoop (Step)

inductive Mode where
  | stopAfter (terms : Nat)
  | skipAll
  deriving Lean.ToExpr

structure State where
  i : Nat
  sum : Nat
  deriving DecidableEq

def sums (m : Nat) : State := ⟨m+1,triangle m⟩
def skipped (m : Nat) : State := ⟨m+1,0⟩

def test (limit : Nat) (s : State) : Option Bool :=
  some ((Number.ofNat s.i).le (Number.ofNat limit))

def action : Mode → TryFlow.Action State V
  | .stopAfter m => fun h =>
    TryFlow.condition .undef truth
      (fun s => some (.ok (flag (strict (num s.i) (num (m+1)))),s))
      (fun s => some (.stop none none,s)) empty h
  | .skipAll => TryFlow.condition .undef truth (fun s => some (.ok (flag true),s))
      (fun s => some (.next none none,s)) empty

def body (mode : Mode) : TryFlow.Action State V := fun s => do
  let (r,t) ← action mode s
  match r with
  | .normal _ =>
    let total := t.sum + t.i
    if total ≤ 2^53 then pure (.normal (some (num total)),{t with sum := total})
    else none
  | e => pure (e,t)

def machine (limit : Nat) (mode : Mode) : TryLoop.Loop State V :=
  ⟨test limit,body mode,fun s => if s.i+1 ≤ 2^53 then some {s with i := s.i+1} else none⟩

theorem enter {s limit} (inRange : s.i ≤ limit) (small : limit ≤ 2^53) :
    test limit s = some true := by
  rw [test,Number.natural_le (Nat.le_trans inRange small) small,decide_eq_true inRange]

theorem stop_effect {m} (small : m+1 ≤ 2^53) :
    body (.stopAfter m) (sums m) = some (.stop none (some .undef),sums m) := by
  have selected : action (.stopAfter m) (sums m) =
      some (.stop none (some .undef),sums m) := by
    have eq := (JumpCatch.equal_iff small small).mpr rfl
    rw [action]
    apply TryFlow.condition_iff.mpr
    refine .left (x := flag true) (t := sums m) (result := (.stop none none,sums m)) ?_ rfl rfl
    dsimp only [sums]
    rw [eq]
  rw [body,selected]
  rfl

theorem before_break {k m} (early : k < m) (small : m+1 ≤ 2^53)
    (fits : triangle m ≤ 2^53) :
    body (.stopAfter m) (sums k) =
      some (.normal (some (num (triangle (k+1)))),⟨k+1,triangle (k+1)⟩) := by
  have neq : strict (num (k+1)) (num (m+1)) = false := by
    cases h : strict (num (k+1)) (num (m+1)) with
    | false => rfl
    | true =>
      have lt := Nat.succ_lt_succ early
      exact False.elim (Nat.ne_of_lt lt ((JumpCatch.equal_iff
        (Nat.le_trans (Nat.le_of_lt lt) small) small).mp h))
  have testFalse : action (.stopAfter m) (sums k) =
      some (.normal (some .undef),sums k) := by
    rw [action]
    refine TryFlow.no_else (x := flag false) ?_ rfl
    dsimp only [sums]
    rw [neq]
  have sum := Nat.le_trans (monotone early) fits
  change triangle (k+1) ≤ 2^53 at sum
  rw [body,testFalse,successor]
  rw [successor] at sum
  exact GeneratorMeta.repack rfl (by dsimp only [sums];rw [ite_eq_left sum];rfl)

end JsProof.Test262.JumpSum
