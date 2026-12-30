import Test262ShadowCallTransfer

/-!
Left-to-right argument transfer precedes this transfer. Error objects are
projected to their home realm and constructor. A target's new user state
survives both a non-callable return and a thrown exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

abbrev Call (C S : Type) := World S → Fn C → Val C → List (Val C) → Option (End S (Val C))

def returning (owner : Realm) : End S (Val C) → End S (Val C)
  | (.normal value,t) => transfer owner owner t value
  | (.thrown ..,t) => (.thrown owner .typeError,t)

inductive Returned (owner : Realm) : End S (Val C) → End S (Val C) → Prop where
  | normal : Transferred owner owner t v out → Returned owner (.normal v,t) out
  | abrupt : Returned owner (.thrown r e,t) (.thrown owner .typeError,t)

theorem returning_iff {input : End S (Val C)} :
    returning owner input = out ↔ Returned owner input out := by
  constructor
  · intro eq;subst out
    obtain ⟨tag,t⟩ := input
    cases tag with
    | normal => exact .normal (transfer_iff.mp rfl)
    | thrown => exact .abrupt
  · intro ok;cases ok with
    | normal h => exact transfer_iff.mpr h
    | abrupt => rfl

theorem returning_retains (input : End S (Val C)) :
    (returning owner input).2.state = input.2.state := by
  obtain ⟨tag,t⟩ := input
  cases tag with
  | normal => exact state_unchanged _ _
  | thrown => rfl

theorem copied_exception (owner r : Realm) (e : Fault) (w : World S) :
    returning (C:=C) owner (.thrown r e,w) = (.thrown owner .typeError,w) := rfl

def dispatch (k : Call C S) (owner : Realm) (w : World S)
    (target : Fn C) (receiver : Val C) (args : List (Val C)) : Option (End S (Val C)) :=
  match transmit owner target.realm w args with
  | (.thrown r e,t) => some (.thrown r e,t)
  | (.normal ys,t) =>
    match transfer owner target.realm t receiver with
    | (.thrown r e,u) => some (.thrown r e,u)
    | (.normal self,u) => (k u target self ys).map (returning owner)

inductive Dispatched (k : Call C S) (owner : Realm) (w : World S)
    (target : Fn C) (receiver : Val C) (args : List (Val C)) : End S (Val C) → Prop where
  | argsFail : Sent owner target.realm w args (.thrown r e,t) →
      Dispatched k owner w target receiver args (.thrown r e,t)
  | thisFail : Sent owner target.realm w args (.normal ys,t) →
      Transferred owner target.realm t receiver (.thrown r e,u) →
      Dispatched k owner w target receiver args (.thrown r e,u)
  | entered : Sent owner target.realm w args (.normal ys,t) →
      Transferred owner target.realm t receiver (.normal self,u) →
      k u target self ys = some raw → Returned owner raw out →
      Dispatched k owner w target receiver args out

theorem dispatch_iff {k : Call C S} : dispatch k a w f x vs = some out ↔
    Dispatched k a w f x vs out := by
  constructor
  · intro run
    rw [dispatch] at run
    split at run
    · rename_i r e t sent
      cases run;exact .argsFail (transmit_iff.mp sent)
    · rename_i ys t sent
      split at run
      · rename_i r e u h
        cases run;exact .thisFail (transmit_iff.mp sent) (transfer_iff.mp h)
      · rename_i self u h
        cases invoked : k u f self ys with
        | none => rw [invoked] at run;cases run
        | some raw =>
          rw [invoked] at run
          cases run
          exact .entered (transmit_iff.mp sent) (transfer_iff.mp h) invoked (returning_iff.mp rfl)
  · intro h
    rw [dispatch]
    cases h with
    | argsFail sent => rw [transmit_iff.mpr sent]
    | thisFail sent self =>
      rw [transmit_iff.mpr sent]
      dsimp only
      rw [transfer_iff.mpr self]
    | entered sent self body endp =>
      rw [transmit_iff.mpr sent]
      dsimp only
      rw [transfer_iff.mpr self]
      dsimp only
      rw [body]
      exact congrArg some (returning_iff.mpr endp)

theorem Dispatched.unique {k : Call C S} (h : Dispatched k a w f x vs u)
    (p : Dispatched k a w f x vs v) : u = v :=
  Option.some.inj ((dispatch_iff.mpr h).symm.trans (dispatch_iff.mpr p))

theorem rejection_after_prefix {k : Call C S} {f : Fn C}
    (sent : Sent a f.realm w xs (.normal ys,t)) (tag : Opaque) :
    dispatch k a w (f : Fn C) x (xs ++ .opaque tag :: zs) =
      some (.thrown a .typeError,t) := by
  apply dispatch_iff.mpr
  apply Dispatched.argsFail
  induction xs generalizing ys w with
  | nil => cases sent;exact .stop .blocked
  | cons x xs ih =>
    have first := transmit_iff.mpr sent
    rw [transmit] at first
    split at first
    · cases first
    · rename_i y u one
      dsimp only at first
      cases rest : transmit a f.realm u xs with
      | mk tag s =>
        rw [rest] at first
        cases tag with
        | thrown => cases first
        | normal =>
          cases first
          exact .step (rest:=.thrown a .typeError) (transfer_iff.mp one)
            (ih (transmit_iff.mp rest))

end JsProof.Test262.ShadowCall
