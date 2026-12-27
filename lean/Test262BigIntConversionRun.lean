import Test262BigIntConversionLoop

/-! The source checker verifies each assertion against a transition.
A caught exception preserves the post-ToPrimitive effects. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntConversion
open Values

inductive Op where
  | assign (x : Text)
  | build (bound : Nat) (suffix : Text)
  | expect (x : Arg) (r : Result)
  | count (n : Nat)
  | flag (b : Bool)
  deriving Repr, Lean.ToExpr

def step (s : State) : Op → Option State
  | .assign text => some {s with text}
  | .build n chunk =>
    if n ≤ 1024 ∧ chunk.length ≤ 1024 then
      let text := s.text ++ copies chunk n
      if text.length ≤ 9007199254740991 then some {s with text} else none
    else none
  | .expect x expected => do
    let (_,r,t) ← evaluate s x
    if r = expected then return t else none
  | .count n => if s.calls = n then some s else none
  | .flag b => if s.first = b then some s else none

inductive Transition (s : State) : Op → State → Prop where
  | assign : Transition s (.assign text) {s with text}
  | build : Iterations n chunk 0 s.text text → text.length ≤ 9007199254740991 →
      Transition s (.build n chunk) {s with text}
  | expect : Evaluation s x log r t → Transition s (.expect x r) t
  | count : s.calls = n → Transition s (.count n) s
  | flag : s.first = b → Transition s (.flag b) s

theorem stepped (ok : step s op = some t) : Transition s op t := by
  cases op with
  | assign => cases ok; exact .assign
  | build n chunk =>
    rw [step] at ok
    split at ok
    next good =>
      dsimp only at ok
      split at ok
      next size =>
        cases ok
        exact .build (loop (Nat.le_trans good.1 (by decide)) _ _) size
      next => cases ok
    next => cases ok
  | expect _ e =>
    rw [step] at ok
    obtain ⟨⟨_,r,u⟩,ev,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    change (if r = e then some u else none) = some t at ok
    split at ok
    next same => cases same; cases ok; exact .expect (evaluation_iff.mp ev)
    next => cases ok
  | count =>
    rw [step] at ok
    split at ok
    next same => cases ok; exact .count same
    next => cases ok
  | flag =>
    rw [step] at ok
    split at ok
    next same => cases ok; exact .flag same
    next => cases ok

abbrev Program := List Op

def run : State → Program → Option State
  | s,[] => some s
  | s,o :: os => do run (← step s o) os

inductive Trace : State → Program → State → Prop where
  | done : Trace s [] s
  | next : Transition s o t → Trace t os u → Trace s (o :: os) u

theorem trace (ok : run s p = some t) : Trace s p t := by
  induction p generalizing s with
  | nil => cases ok; exact .done
  | cons _ _ ih =>
    rw [run] at ok
    obtain ⟨_,now,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (stepped now) (ih rest)

def check (p : Program) : Bool := (run {} p).isSome

def Verified (p : Program) := ∃ finalState, Trace {} p finalState

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases run : BigIntConversion.run {} p with
  | none => rw [run] at ok; cases ok
  | some out => exact ⟨out,trace run⟩

end JsProof.Test262.BigIntConversion
