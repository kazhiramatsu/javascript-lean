import Test262ShadowEval

/-!
ShadowRealm proposal §§2.3, 3.1.5. The type of executable code and the
host-independent state are parameters. Transfer never coerces objects,
never unwraps functions, and has no access to the user's state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

abbrev Realm := Nat

/-- Live proxies obtain their realm through their target. The identity
of a newly wrapped callable is distinct from that of its target even
if the target already has a wrapped-function slot. -/
inductive Fn (C : Type) where
  | closure (realm id : Nat) (code : C)
  | proxy (id : Nat) (target : Fn C)
  | wrapped (realm id : Nat) (target : Fn C)
  deriving Repr, DecidableEq

def Fn.realm : Fn C → Realm
  | .closure r .. | .wrapped r .. => r
  | .proxy _ f => f.realm

def Fn.id : Fn C → Nat
  | .closure _ i _ | .wrapped _ i _ | .proxy i _ => i

inductive Opaque where
  | global | zeroProto | hooks | array | proxy | generator | promise | object
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Val (C : Type) where
  | data (v : Datum)
  | symbol (key : Nat)
  | opaque (kind : Opaque)
  | fn (f : Fn C)
  deriving Repr, DecidableEq

def Val.undef : Val C := .data .undef
def Val.num (n : Nat) : Val C := .data (.number (.ofNat n))

inductive Fault where
  | typeError | error
  deriving Repr, DecidableEq

inductive Completion (A : Type) where
  | normal (value : A)
  | thrown (realm : Realm) (kind : Fault)
  deriving Repr, DecidableEq

def Completion.map (f : A → B) : Completion A → Completion B
  | .normal x => .normal (f x)
  | .thrown r e => .thrown r e

structure World (S : Type) where
  next : Nat
  state : S
  deriving Repr, DecidableEq

abbrev End (S A : Type) := Completion A × World S

def World.fresh (w : World S) := {w with next := w.next+1}

def World.create (w : World S) (r : Realm) (c : C) : Fn C × World S :=
  (.closure r w.next c,w.fresh)

/-- Only stable, non-throwing metadata in this layer. Abrupt copying
and proxy revocation are handled by ShadowWrap instead. -/
def transfer (caller receiver : Realm) (w : World S) : Val C → End S (Val C)
  | .data x => (.normal (.data x),w)
  | .symbol k => (.normal (.symbol k),w)
  | .opaque _ => (.thrown caller .typeError,w)
  | .fn f => (.normal (.fn (.wrapped receiver w.next f)),w.fresh)

inductive Transferred (caller receiver : Realm) (w : World S) : Val C → End S (Val C) → Prop where
  | data : Transferred caller receiver w (.data v) (.normal (.data v),w)
  | symbol : Transferred caller receiver w (.symbol k) (.normal (.symbol k),w)
  | blocked : Transferred caller receiver w (.opaque k) (.thrown caller .typeError,w)
  | wrapped : Transferred caller receiver w (.fn f)
      (.normal (.fn (.wrapped receiver w.next f)),w.fresh)

theorem transfer_iff {v : Val C} :
    transfer a b w v = out ↔ Transferred a b w v out := by
  constructor
  · intro ok;subst out;cases v <;> constructor
  · intro h;cases h <;> rfl

theorem state_unchanged (w : World S) (v : Val C) :
    (transfer a b w v).2.state = w.state := by cases v <;> rfl

theorem repeated (w : World S) (f : Fn C) (u v : Realm) :
    transfer a u w (.fn f) = (.normal (.fn (.wrapped u w.next f)),w.fresh) ∧
    transfer a v w.fresh (.fn f) = (.normal (.fn (.wrapped v (w.next+1) f)),w.fresh.fresh) ∧
    (Fn.wrapped u w.next f).id ≠ (Fn.wrapped v (w.next+1) f).id :=
  ⟨rfl,rfl,Nat.ne_of_lt (Nat.lt_succ_self _)⟩

theorem reject_every_object (caller target : Realm) (w : World S) (tag : Opaque) :
    transfer caller target w (Val.opaque (C:=C) tag) = (.thrown caller .typeError,w) := rfl

def transmit (a b : Realm) (w : World S) : List (Val C) → End S (List (Val C))
  | [] => (.normal [],w)
  | v::xs =>
    match transfer a b w v with
    | (.thrown r e,t) => (.thrown r e,t)
    | (.normal y,t) =>
      let (rest,s) := transmit a b t xs
      (rest.map (y :: ·),s)

inductive Sent (a b : Realm) : World S → List (Val C) → End S (List (Val C)) → Prop where
  | nil : Sent a b w [] (.normal [],w)
  | stop : Transferred a b w x (.thrown r e,t) → Sent a b w (x::xs) (.thrown r e,t)
  | step : Transferred a b w x (.normal y,t) → Sent a b t xs (rest,s) →
      Sent a b w (x::xs) (rest.map (y :: ·),s)

theorem transmit_iff {xs : List (Val C)} :
    transmit a b w xs = out ↔ Sent a b w xs out := by
  constructor
  · intro ok;subst out
    induction xs generalizing w with
    | nil => exact .nil
    | cons v xs ih =>
      rw [transmit]
      cases eq : transfer a b w v with
      | mk tag t =>
        cases tag with
        | thrown => exact .stop (transfer_iff.mp eq)
        | normal y =>
          dsimp only
          cases done : transmit a b t xs with
          | mk rest s =>
            have h := ih (w:=t)
            rw [done] at h
            exact .step (transfer_iff.mp eq) h
  · intro h
    induction h with
    | nil => rfl
    | stop eq => rw [transmit,transfer_iff.mpr eq]
    | step eq _ ih =>
      rw [transmit,transfer_iff.mpr eq]
      dsimp only
      rw [ih]

theorem Sent.before_receiver {xs : List (Val C)}
    (sent : Sent a b w xs (out,t)) : w.state = t.state ∧ w.next ≤ t.next := by
  generalize h : (out,t) = u at sent
  induction sent with
  | nil => cases h;exact ⟨rfl,Nat.le_refl _⟩
  | stop bad => cases h;cases bad;exact ⟨rfl,Nat.le_refl _⟩
  | step one _ ih =>
    cases h
    have p := ih rfl
    cases one with
    | data | symbol => exact p
    | wrapped => exact ⟨p.1,Nat.le_trans (Nat.le_succ _) p.2⟩

end JsProof.Test262.ShadowCall
