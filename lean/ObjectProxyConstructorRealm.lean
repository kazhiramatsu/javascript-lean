import ObjectConstructorRealm
import ObjectProxyRevocation

/-! GetFunctionRealm for ordinary functions and proxy layers, followed
by GetPrototypeFromConstructor. An object-valued prototype bypasses
realm lookup. The fallback sees the state after the property read.
Missing fuel, unknown ordinary functions and bound functions are outside
this projection. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ProxyConstructorRealm
open ConstructorRealm (Realm Default protoKey)
open Proxies
open Proxies.Forward (Links)

variable {S : Type}

structure Ops (S : Type) where
  link : Links S
  base : Heap S → ObjectId → Option Realm

def resolve (ops : Ops S) (h : Heap S) : Nat → ObjectId → Option (Outcome S Realm)
  | 0,_ => none
  | n+1,i =>
    match ops.link h i with
    | .ordinary => (ops.base h i).map fun realm => (.normal realm,h)
    | .live t _ => resolve ops h n t
    | .revoked => some (.typeError,h)

inductive Resolved (ops : Ops S) (h : Heap S) : Nat → ObjectId → Outcome S Realm → Prop where
  | ordinary : ops.link h i = .ordinary → ops.base h i = some r →
    Resolved ops h (n+1) i (.normal r,h)
  | revoked : ops.link h i = .revoked → Resolved ops h (n+1) i (.typeError,h)
  | proxy : ops.link h i = .live t q → Resolved ops h n t out →
    Resolved ops h (n+1) i out

theorem resolve_iff {ops : Ops S} :
    resolve ops h n i = some out ↔ Resolved ops h n i out := by
  constructor
  · induction n generalizing i with
    | zero => intro bad;cases bad
    | succ n ih =>
      rw [resolve]
      cases atLink : ops.link h i with
      | ordinary =>
        cases base : ops.base h i with
        | none => intro bad;cases bad
        | some r => intro eq;cases eq;exact .ordinary atLink base
      | revoked => intro eq;cases eq;exact .revoked atLink
      | live t q => exact fun ok => .proxy atLink (ih ok)
  · intro proof
    induction proof with
    | ordinary atLink base => rw [resolve,atLink,base];rfl
    | revoked atLink => rw [resolve,atLink]
    | proxy atLink _ ih => rw [resolve,atLink];exact ih

def choose (ops : Ops S) (n : Nat) (i : ObjectId) (fallback : Default)
    (v : Value) (t : Heap S) : Option (Outcome S ObjectId) :=
  match v with
  | .object p => some (.normal p,t)
  | .primitive _ | .symbol _ => Outcome.after (resolve ops t n i) fun r u => some (.normal (fallback r),u)

def read (ops : Ops S) (n : Nat) (i : ObjectId) (fallback : Default)
    (access : Option (Outcome S Value)) :=
  Outcome.after access (choose ops n i fallback)

theorem object (ops : Ops S) (n i : Nat) (fallback : Default) (p : ObjectId) (h : Heap S) :
    read ops n i fallback (some (.normal (.object p),h)) = some (.normal p,h) := rfl

theorem revoked_after {ops : Ops S} (dead : ops.link h i = .revoked)
    (n : Nat) (fallback : Default) {v : Value} (nonobj : ∀ j, v ≠ .object j) :
    read ops (n+1) i fallback (some (.normal v,h)) = some (.typeError,h) := by
  have lookup : resolve ops h (n+1) i = some (.typeError,h) :=
    resolve_iff.mpr (.revoked dead)
  change choose ops (n+1) i fallback v h = _
  cases v with
  | object j => exact False.elim (nonobj j rfl)
  | primitive | symbol =>
    rw [choose,lookup]
    rfl

theorem live_after {ops : Ops S} (seen : Resolved ops h n i (.normal r,h))
    (fallback : Default) {v : Value} (nonobj : ∀ j, v ≠ .object j) :
    read ops n i fallback (some (.normal v,h)) = some (.normal (fallback r),h) := by
  change choose ops n i fallback v h = _
  cases v with
  | object j => exact False.elim (nonobj j rfl)
  | primitive | symbol =>
    rw [choose, resolve_iff.mpr seen]
    rfl

def allocate (ops : Ops S) (n : Nat) (i : ObjectId) (fallback : Default)
    (access : Option (Outcome S Value)) :=
  Outcome.after (read ops n i fallback access) fun p t =>
    let (j,u) := t.allocate (ConstructorRealm.instanceObject p)
    some (.normal j,u)

theorem no_allocation {ops : Ops S} (failure : read ops n i fallback src = some (.typeError,t)) :
    allocate ops n i fallback src = some (.typeError,t) := by
  rw [allocate,failure]
  rfl

end JsProof.Objects.ProxyConstructorRealm
