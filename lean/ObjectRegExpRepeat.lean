import ObjectRegExpCursor

/-! ECMA-262 (2025) §22.2.2.3.1 RepeatMatcher. The recursive
continuation cannot accept the same end index after the minimum
has been met. Each attempt clears exactly its own nested captures.
A failed greedy continuation can still take the shorter branch. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore

abbrev Runner := Nat → Option Nat → Matcher

structure Repeat where
  body : Matcher
  slots : List Nat
  greedy : Bool

def decrease (u : Option Nat) := u.map (· - 1)

def Repeat.step (r : Repeat) (next : Runner) (lo : Nat) (hi : Option Nat) : Matcher :=
  fun x k => r.body (x.clear r.slots) fun y =>
    if lo = 0 ∧ y.index = x.index then none else next (lo-1) (decrease hi) y k

def Repeat.frame (r : Repeat) (next : Runner) (lo : Nat) (hi : Option Nat) : Matcher :=
  if hi = some 0 then epsilon
  else if lo ≠ 0 then r.step next lo hi
  else if r.greedy then either (r.step next lo hi) epsilon
  else either epsilon (r.step next lo hi)

def Repeat.loop (r : Repeat) : Nat → Runner
  | 0 => fun _ _ => epsilon
  | n+1 => r.frame (r.loop n)

variable {r : Repeat} {a b : Runner}

theorem Repeat.step_forward (ok : Forward r.body) (next : ∀ l u, Forward (a l u))
    (lo : Nat) (hi : Option Nat) : Forward (r.step a lo hi) := by
  constructor
  · intro x k z hit
    rw [step] at hit
    obtain ⟨y,made,rest⟩ := ok.success _ _ z hit
    split at rest
    next => cases rest
    next =>
      obtain ⟨t,more,result⟩ := (next _ _).success y k z rest
      exact ⟨t,((Before.clear x _).trans made).trans more,result⟩
  · intro x k t agree
    rw [step,step]
    apply ok.congruent
    intro y made
    split
    · rfl
    · exact (next _ _).congruent y k t fun z more =>
        agree z (((Before.clear x _).trans made).trans more)

theorem Repeat.frame_forward (ok : Forward r.body) (next : ∀ l u, Forward (a l u))
    (lo : Nat) (hi : Option Nat) : Forward (r.frame a lo hi) := by
  have step := r.step_forward ok next lo hi
  rw [frame]
  split
  · exact empty_forward
  split
  · exact step
  split
  · exact step.either empty_forward
  · exact empty_forward.either step

theorem Repeat.loop_forward (ok : Forward r.body) (n lo : Nat) (hi : Option Nat) :
    Forward (r.loop n lo hi) := by
  induction n generalizing lo hi with
  | zero => exact empty_forward
  | succ n ih => exact r.frame_forward ok ih lo hi

def budget (lo : Nat) (x : Cursor) := lo + x.rest.length

theorem decreases (made : Before x y) (permitted : ¬(lo = 0 ∧ y.index = x.index)) :
    budget (lo-1) y < budget lo x := by
  unfold budget
  cases lo with
  | zero => exact Nat.add_lt_add_left (made.shorter (fun eq => permitted ⟨rfl,eq⟩)) 0
  | succ n =>
    rw [Nat.succ_add]
    exact Nat.lt_succ_of_le (Nat.add_le_add_left made.remaining n)

theorem Repeat.step_congruent (ok : Forward r.body)
    (agree : ∀ y, budget (lo-1) y < budget lo x →
      a (lo-1) (decrease hi) y k = b (lo-1) (decrease hi) y k) :
    r.step a lo hi x k = r.step b lo hi x k := by
  rw [step,step]
  apply ok.congruent
  intro y made
  split
  · rfl
  next allowed => exact agree y (decreases ((Before.clear x _).trans made) allowed)

theorem Repeat.frame_congruent (ok : Forward r.body)
    (agree : ∀ y, budget (lo-1) y < budget lo x →
      a (lo-1) (decrease hi) y k = b (lo-1) (decrease hi) y k) :
    r.frame a lo hi x k = r.frame b lo hi x k := by
  have same := r.step_congruent ok agree
  rw [frame,frame]
  split
  · rfl
  split
  · exact same
  split <;> rw [either,either,same]

end JsProof.Objects.RegExpCore
