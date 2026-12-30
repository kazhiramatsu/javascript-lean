import Test262ShadowCallInvocation

/-!
Call stack for closed, live functions. Scope effects belong to the
executed closure. A transparent proxy delegates to its target. A wrapped
function creates a boundary on every call, including repeated wrappers.
No fuel corresponds to no result, never to a catchable JavaScript error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

/-- The body receives the call operation at smaller fuel, the lexical
realm of its own closure and the identity of the callee. -/
abbrev Executor (C S : Type) := Call C S → World S → Realm → Nat → C →
  Val C → List (Val C) → Option (End S (Val C))

def invoke (body : Executor C S) : Nat → Call C S
  | 0 => fun _ _ _ _ => none
  | n+1 => fun w f x vs =>
    match f with
    | .closure r i c => body (invoke body n) w r i c x vs
    | .proxy _ g => invoke body n w g x vs
    | .wrapped r _ g => dispatch (invoke body n) r w g x vs

inductive Applies (body : Executor C S) : Nat → World S → Fn C → Val C →
    List (Val C) → End S (Val C) → Prop where
  | enter : body (invoke body n) w r i c x vs = some out →
      Applies body (n+1) w (.closure r i c) x vs out
  | proxy : Applies body n w f x vs out →
      Applies body (n+1) w (.proxy i f) x vs out
  | wrapper : Dispatched (invoke body n) r w f x vs out →
      Applies body (n+1) w (.wrapped r i f) x vs out

theorem invoke_iff {body : Executor C S} : invoke body n w f x vs = some out ↔
    Applies body n w f x vs out := by
  constructor
  · intro ok
    induction n generalizing f with
    | zero => cases ok
    | succ n ih =>
      cases f with
      | closure => exact .enter ok
      | proxy => exact .proxy (ih ok)
      | wrapped => exact .wrapper (dispatch_iff.mp ok)
  · intro ok
    induction ok with
    | enter h => exact h
    | proxy _ ih => exact ih
    | wrapper h => exact dispatch_iff.mpr h

def Extends (k j : Call C S) :=
  ∀ w f self args out, k w f self args = some out → j w f self args = some out

def Stable (body : Executor C S) :=
  ∀ k j, Extends k j → ∀ w r i c self args out,
    body k w r i c self args = some out → body j w r i c self args = some out

theorem Dispatched.extends (h : Dispatched k r w f x vs out) (more : Extends k j) :
    Dispatched j r w f x vs out := by
  cases h with
  | argsFail s => exact .argsFail s
  | thisFail s p => exact .thisFail s p
  | entered s p q t => exact .entered s p (more _ _ _ _ _ q) t

theorem monotone (stable : Stable body) (more : n ≤ m) :
    Extends (invoke body n) (invoke body m) := by
  induction n generalizing m with
  | zero => intro _ _ _ _ _ h;cases h
  | succ n ih =>
    cases m with
    | zero => cases more
    | succ m =>
      have step := ih (Nat.le_of_succ_le_succ more)
      intro w f x vs out h
      cases f with
      | closure => exact stable _ _ step _ _ _ _ _ _ _ h
      | proxy => exact step _ _ _ _ _ h
      | wrapped => exact dispatch_iff.mpr ((dispatch_iff.mp h).extends step)

theorem Applies.unique (stable : Stable body)
    (h : Applies body n w f x vs u) (p : Applies body m w f x vs v) : u = v := by
  have left := monotone stable (Nat.le_max_left n m) _ _ _ _ _ (invoke_iff.mpr h)
  have right := monotone stable (Nat.le_max_right n m) _ _ _ _ _ (invoke_iff.mpr p)
  exact Option.some.inj (left.symm.trans right)

end JsProof.Test262.ShadowCall
