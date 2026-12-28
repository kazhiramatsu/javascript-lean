import Test262JumpGroupLoop

/-!
Three orders of update have the same projected post-state when the target is anywhere in the label list. In a classic for the update occurs after the continuing transfer. In while and do it precedes the counter statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)
open TryLoop (Trace Step)

def atIndex (s : State) (k : Nat) : State :=
  {s with i := some k,count := k}

theorem count_result (s : State) (target : String) (msg : Text)
    (fits : s.count+1 ≤ 2^53) :
    increment target msg s =
      some (.next (some target) (some (.number s.count)),{s with count := s.count+1}) := by
  unfold increment sequence count
  rw [successor_iff.mpr ⟨fits,rfl⟩]
  rfl

theorem before_count {s : State} {k : Nat} (target : String) (msg : Text)
    (fits : k+1 ≤ 2^53) :
    sequence bumpI (increment target msg) (atIndex s k) =
      some (.next (some target) (some (.number k)),atIndex s (k+1)) := by
  let changed := write .i (k+1) (atIndex s k)
  have inc : bumpI (atIndex s k) =
      some (.normal (some (.number k)),changed) := by
    unfold bumpI bump
    dsimp only [atIndex,read,bind,Option.bind]
    rw [successor_iff.mpr ⟨fits,rfl⟩]
    rfl
  unfold sequence
  rw [inc]
  change (do pure (TryFlow.restore (Atom.number k) (← increment target msg changed))) = _
  rw [count_result changed target msg fits]
  rfl

theorem test_at {s : State} {n k : Nat} (fits : n ≤ 2^53) (small : k ≤ n) :
    test .i n (atIndex s k) = some (decide (k < n)) := by
  unfold test
  dsimp only [atIndex,read,bind,Option.bind,guard]
  rw [ite_eq_left (And.intro (Nat.le_trans small fits) fits)]
  rfl

def numeric (form : Form) (target : String) (msg : Text) (n : Nat)
    (ls : List String) := (Numeric.direct form target msg).model n ls

theorem single_step {target ls} (hit : target ∈ ls) (msg : Text)
    (s : State) (form : Form) (pre : Bool) (prior : Atom)
    {k n : Nat} (inside : k < n) (fits : n ≤ 2^53) :
    Step (numeric form target msg n ls) pre prior (atIndex s k)
      (.more (.number k) (atIndex s (k+1))) := by
  have cond : (numeric form target msg n ls).condition pre (atIndex s k) = some true := by
    cases pre with
    | false => rfl
    | true =>
      change test .i n (atIndex s k) = _
      rw [test_at fits (Nat.le_of_lt inside),decide_eq_true inside]
  have small : k+1 ≤ 2^53 := Nat.le_trans inside fits
  cases form with
  | classic =>
    refine .more cond (continues hit msg (atIndex s k) small) rfl ?_
    change bump .i _ = _
    unfold bump
    dsimp only [atIndex,read,bind,Option.bind]
    rw [successor_iff.mpr ⟨small,rfl⟩]
    rfl
  | pre | post =>
    have acted := TryLoop.routed (ls := ls) (before_count (s := s) target msg small)
    rw [TryLoop.route,ite_eq_left (TryLoop.receives_iff.mpr hit)] at acted
    exact .more cond acted rfl rfl

end JsProof.Test262.JumpGroup
