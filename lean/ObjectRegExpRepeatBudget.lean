import ObjectRegExpRepeat

/-! A sufficient bound comes from the actual input and the required
minimum. Independence from all larger bounds yields the unrestricted
RepeatMatcher equation. There is no user-supplied matching fuel. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore

variable {r : Repeat}

theorem Repeat.stable (ok : Forward r.body) (enough : budget lo x < a)
    (extra : budget lo x < b) (hi : Option Nat) (k : Continue) :
    r.loop a lo hi x k = r.loop b lo hi x k := by
  induction a generalizing b x lo hi with
  | zero => exact False.elim (Nat.not_lt_zero _ enough)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ extra)
    | succ b =>
      rw [loop,loop]
      apply r.frame_congruent ok
      intro y less
      exact ih (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ enough))
        (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ extra)) _

def Repeat.run (r : Repeat) : Runner :=
  fun lo hi x k => r.loop (budget lo x + 1) lo hi x k

theorem Repeat.equation (ok : Forward r.body) (lo : Nat) (hi : Option Nat)
    (x : Cursor) (k : Continue) :
    r.run lo hi x k = r.frame r.run lo hi x k := by
  change r.loop (budget lo x+1) lo hi x k = _
  rw [loop]
  apply r.frame_congruent ok
  intro y less
  exact r.stable ok less (Nat.lt_succ_self _) _ _

theorem Repeat.forward (ok : Forward r.body) (lo : Nat) (hi : Option Nat) :
    Forward (r.run lo hi) := by
  constructor
  · intro x k z hit
    exact (r.loop_forward ok (budget lo x+1) lo hi).success x k z hit
  · intro x k t agree
    exact (r.loop_forward ok (budget lo x+1) lo hi).congruent x k t agree

theorem Repeat.greedy_branch (ok : Forward r.body) (more : hi ≠ some 0) (greedy : r.greedy = true)
    (x : Cursor) (k : Continue) :
    r.run 0 hi x k = (r.step r.run 0 hi x k <|> k x) := by
  rw [r.equation ok,frame,ite_eq_right more,ite_eq_right (fun h => h rfl),ite_eq_left greedy]
  rfl

theorem Repeat.lazy_branch (ok : Forward r.body) (more : hi ≠ some 0) (lazy : r.greedy = false)
    (x : Cursor) (k : Continue) :
    r.run 0 hi x k = (k x <|> r.step r.run 0 hi x k) := by
  rw [r.equation ok,frame,ite_eq_right more,ite_eq_right (fun h => h rfl),lazy]
  rfl

theorem zero_width (slots : List Nat) (greedy : Bool) (x : Cursor) (k : Continue) :
    (Repeat.mk epsilon slots greedy).run 0 none x k = k x := by
  have stop (g : Bool) :
      let r := Repeat.mk epsilon slots g
      r.step r.run 0 none x k = none := by
    dsimp only [Repeat.step,epsilon]
    exact ite_eq_left ⟨rfl,rfl⟩
  cases greedy with
  | false =>
    rw [Repeat.lazy_branch empty_forward (by decide) rfl,stop false]
    cases k x <;> rfl
  | true =>
    rw [Repeat.greedy_branch empty_forward (by decide) rfl,stop true]
    rfl

end JsProof.Objects.RegExpCore
