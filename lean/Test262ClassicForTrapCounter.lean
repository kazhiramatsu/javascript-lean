import Test262ClassicForTrapEffects

/-!
An absent condition is always true. The update in the body is
prefix increment, so the value compared and the stored counter both
include the last increment even when the body throws. The rank proof
ranges over naturals. The reader bounds all source numbers by 1000.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForTrap
open ClassicFor (Action Begin Countdown Execution Final Loop Tick Trace always skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

def counted (k : Nat) : Frame := {store := {counter := k}}

def nextCount (s : Frame) : Frame :=
  {s with store := {s.store with counter := s.store.counter+1}}

def exercise (limit x : Nat) (s : Frame) : Exit × Frame :=
  let t := nextCount s
  if limit < t.store.counter then (.raised .ordinary,fail (.num x) t)
  else (.normal (some .undef),t)

def spinning (limit x : Nat) : Loop Frame := ⟨skip,skip,always,exercise limit x,skip⟩

def invariant (limit left : Nat) (_ : Scalar) (s : Frame) :=
  ∃ k, s = counted k ∧ k + left = limit

def caughtAt (limit x : Nat) := failed .body (.num x) (counted (limit+1))

theorem finish_count (limit x : Nat) :
    exercise limit x (counted limit) =
      (.raised .ordinary,fail (.num x) (counted (limit+1))) := by
  change (if limit < limit+1 then _ else _) = _
  exact ite_eq_left (Nat.lt_succ_self _)

theorem one_more (x : Nat) {k limit} (fits : k+1 ≤ limit) :
    exercise limit x (counted k) = (.normal (some .undef),counted (k+1)) := by
  change (if limit < k+1 then _ else _) = _
  exact ite_eq_right (Nat.not_lt.mpr fits)

theorem counted_trace (limit x) :
    Countdown (spinning limit x) [] (invariant limit) (caughtAt limit x) := by
  constructor
  · rintro v s ⟨k,rfl,eq⟩
    change k = limit at eq
    subst k
    exact .stop (e := .raised .ordinary) rfl rfl (finish_count limit x) rfl
  · rintro n v s ⟨k,rfl,eq⟩
    have next : k+1+n = limit := by rw [Nat.succ_add];exact eq
    have fits : k+1 ≤ limit := next ▸ Nat.le_add_right _ _
    exact ⟨_,_,.loop rfl rfl (one_more x fits) rfl rfl rfl,k+1,rfl,next⟩

theorem count_exact (limit x) :
    Execution (spinning limit x) [] (limit+1) {} (caughtAt limit x) :=
  (counted_trace limit x).cost (.ready rfl rfl)
    ⟨0,rfl,Nat.zero_add _⟩

end JsProof.Test262.ClassicForTrap
