import ObjectRegExpBoundary

/-! ECMA-262 (2025) §22.2.2.4. Forward lookahead runs with its
own identity continuation. A later rejection cannot force a second
match inside the assertion. Only positive success exposes captures. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open RegExpCore (Cursor Matcher Forward Before Continue)

def reset (x y : Cursor) : Cursor := {x with captures := y.captures}

theorem stationary (x y : Cursor) : Before x (reset x y) := ⟨[],rfl,rfl⟩

def peek (positive : Bool) (m : Matcher) : Matcher := fun x k =>
  match m x some with
  | some y => if positive then k (reset x y) else none
  | none => if positive then none else k x

variable {m : Matcher} {x y : Cursor}

theorem positive (hit : m x some = some y) (k : Continue) :
    peek true m x k = k (reset x y) := by rw [peek,hit];rfl

theorem negative (miss : m x some = none) (k : Continue) :
    peek false m x k = k x := by rw [peek,miss];rfl

theorem atomic (hit : m x some = some y) (refused : k (reset x y) = none) :
    peek true m x k = none := (positive hit k).trans refused

theorem negative_refuses (hit : m x some = some y) (k : Continue) :
    peek false m x k = none := by rw [peek,hit];rfl

theorem transferred (x y : Cursor) (i : Nat) :
    (reset x y).index = x.index ∧ (reset x y).rest = x.rest ∧
      (reset x y).slot i = y.slot i := ⟨rfl,rfl,rfl⟩

theorem peek_forward (b : Bool) (matcher : Matcher) : Forward (peek b matcher) := by
  constructor
  · intro u k z ok
    rw [peek] at ok
    split at ok
    next v _ =>
      split at ok
      · exact ⟨_,stationary u v,ok⟩
      · cases ok
    next =>
      split at ok
      · cases ok
      · exact ⟨_,.refl u,ok⟩
  · intro u k t same
    rw [peek,peek]
    split
    next v _ => rw [same _ (stationary u v)]
    next => rw [same _ (.refl u)]

end JsProof.Objects.RegExpContext
