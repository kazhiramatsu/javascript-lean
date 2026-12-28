import Test262JumpGroupLoop

/-!
For any disjoint inner target set and admissible inner bound at least two, the first continue reaches the update. The second one escapes without an update, leaving j = 1 even if the bound is larger.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpGroup
open Values (Text)
open TryLoop (Step Trace)
variable {outside inside : String} {ls : List String} {n : Nat}

def inPair (s : State) (k : Nat) : State :=
  {s with count := s.count+k,j := some k}

theorem enters_pair {k : Nat} (s : State) (small : n ≤ 2^53) (inside : k < n) :
    test .j n (inPair s k) = some true := by
  unfold test
  dsimp only [inPair,read,bind,Option.bind,guard]
  rw [ite_eq_left (And.intro (Nat.le_trans (Nat.le_of_lt inside) small) small),decide_eq_true inside]
  rfl

theorem count_writes (s : State) (small : s.count+1 ≤ 2^53) :
    count s = some (.normal (some (.number s.count)),{s with count := s.count+1}) := by
  unfold count
  rw [successor_iff.mpr ⟨small,rfl⟩];rfl

theorem paired (localHit : inside ∈ ls) (miss : outside ∉ ls)
    (enough : 2 ≤ n) (fits : n ≤ 2^53) (msg : Text) (s : State)
    (safe : s.count+2 ≤ 2^53) :
    (Inner.pair n outside inside msg).action ls s =
      some (.next (some outside) (some .undef),{s with count := s.count+2,j := some 1}) := by
  let p := Inner.pair n outside inside msg
  let first := {s with count := s.count+1,j := some 0}
  let second := {s with count := s.count+2,j := some 1}
  have localJump : p.body (inPair s 0) = some (.next (some inside) (some .undef),first) := by
    dsimp only [p,Inner.body]
    rw [sequence,count_writes (inPair s 0) (Nat.le_trans (Nat.le_succ (s.count+1)) safe)]
    rfl
  have outerJump : p.body (inPair s 1) = some (.next (some outside) (some .undef),second) := by
    dsimp only [p,Inner.body]
    rw [sequence,count_writes (inPair s 1) safe]
    rfl
  have go := TryLoop.routed (ls := ls) localJump
  rw [TryLoop.route,ite_eq_left (TryLoop.receives_iff.mpr localHit)] at go
  have leave := TryLoop.routed (ls := ls) outerJump
  rw [TryLoop.route,ite_eq_right (fun h => miss (TryLoop.receives_iff.mp h))] at leave
  have test0 := enters_pair s fits (Nat.lt_of_lt_of_le (show 0 < 2 by decide) enough)
  have test1 := enters_pair s fits (show 1 < n from enough)
  have run : Trace (p.model ls) 2 true .undef (p.init s)
      (.next (some outside) (some .undef),second) :=
    .more (t := inPair s 1) (x := .undef) (.more test0 go rfl rfl)
      (.done (.exit (m := p.model ls) (pre := true) (s := inPair s 1) test1 leave rfl))
  exact nested_iff.mpr ⟨_,2,Nat.le_trans enough (Nat.le_succ n),run,pass_continue ls _ _⟩

end JsProof.Test262.JumpGroup
