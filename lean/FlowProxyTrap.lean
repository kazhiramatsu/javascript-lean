import FlowProperty
import ObjectProxyForward

/-!
Proxy internal methods share GetMethod and forwarding. An absent trap
uses the selected target, in the state returned by the handler lookup.
A selected trap retains both identities across revocation. The smallest
proxy address is strictly greater than its target in an allocated chain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Proxies.Forward (Endpoint methodValue)

def links (h : Heap) (i : Nat) : Objects.Proxies.Link :=
  match link h i with
  | .ordinary => .ordinary
  | .revoked => .revoked
  | .live p => .live p.target p.handler

def enabled (m : Module) (h : Heap) (id : Nat) : Bool :=
  (Module.callableIn m h id).isSome

def lift {α : Type} : Objects.Completion α → Exit α
  | .normal v => .ok v
  | .typeError => .error .typeError
  | .throwValue v => .error (.throwValue v)

def method (m : Module) (handler : Nat) (name : Key) : Action (Option Nat) :=
  Act.bind (Act.readAt m handler name) fun v =>
    .read fun s => .done (lift (methodValue (enabled m) s.heap v).1)

def route (m : Module) (name : Key) : Nat → Nat → Action Endpoint
  | 0,_ => .blocked "invalid proxy chain"
  | n+1,i => .read fun s =>
    match links s.heap i with
    | .ordinary => Act.pure (.ordinary i)
    | .revoked => Act.stop .typeError
    | .live target handler =>
      Act.bind (method m handler name) fun
        | none => route m name n target
        | some f => Act.pure (.trap f handler target)

def through {α : Type} (m : Module) (i : Nat) (name : Key) (direct : Nat → Action α)
    (trapped : Nat → Nat → Nat → Action α) : Action α :=
  Act.bind (route m name (i + 1) i) fun
    | .ordinary base => direct base
    | .trap f handler target => trapped f handler target

def trap (f handler target : Nat) (args : List Val) : Action Val :=
  .send (.invoke f (.object handler) (.object target :: args))

def validated {α : Type} (ok : Bool) (value : α) : Action α :=
  if ok then Act.pure value else Act.stop .typeError

/-- Successful assignment yields the original RHS. Reflection exposes
the Boolean even when the trap rejected the operation. -/
def answer (strict : Bool) (value : Val) (ok : Bool) : Action Val :=
  if strict then validated ok value else Act.pure (flag ok)

/-- The internal array test bypasses handler properties. Revoking any
proxy along the chain turns this observation into a TypeError. -/
def arrayBrand (h : Heap) : Nat → Nat → Option (Exit Bool)
  | 0,_ => none
  | n+1,i =>
    match link h i with
    | .ordinary => some (.ok (isArray h i))
    | .revoked => some (.error .typeError)
    | .live p => arrayBrand h n p.target

def array (h : Heap) (i : Nat) : Action Bool :=
  Act.lift "invalid proxy chain" (arrayBrand h (i+1) i)

end JsProof.Flow.Proxy
