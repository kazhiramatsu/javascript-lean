import Test262ProxyDelegateSyntax

/-!
Function.prototype.call resolves through the proxy chain.
Reflect.apply extracts its arguments through length and indexed Get.
A bound function ignores thisArg even when the outer .call supplied
a different object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyDelegate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden fn)
open Objects.Proxies
open Assign (indexKey lengthKey)
open ProxyForward (Entry initial objectProto functionProto arrayProto callId targetId handlerId
  innerId outerOwner outerId contextId otherId resultId plain links inert invokes
  readThrough getThrough)
open ClassDefinition (Callable Constructible)

def ownRealm (e : Entry) (slot : Nat) : Memory :=
  ProxyForward.initial {} (fn functionProto "hasOwnProperty" 1) .absent e (record slot)

def own : BoundForward.Call State := fun h i self args => do
  guard (i = targetId)
  let .object j := self | none
  let [.primitive (.text name)] := args | none
  let obj ← h.node j
  return (.normal (flag (obj.own (.string name)).isSome),h)

def methodCall (body : BoundForward.Call State) (h : Memory) (self : V) (args : List V) :
    Option Returned := do
  guard (Properties.same (← readV h outerId (key "call")) (.object callId))
  FunctionDispatch.run active (fun _ _ => none) (Forward.call (directCall body) 3)
    h self (.call args) (.object outerId)

def reflect (body : BoundForward.Call State) (h : Memory) (self : V) (args : List V) :
    Option Returned := do
  let (id,t) ← place h args
  FunctionDispatch.run active
    (FunctionDispatch.Effects.provide (ArrayCallback.Dense.base inert) args.length)
    (Forward.call (directCall body) 3) t self (.apply (.object id)) (.object outerId)

theorem reflected {h : Memory} {args : List V} (body : BoundForward.Call State) (self : V)
    (small : args.length ≤ Arrays.maxLength) :
    reflect body h self args =
      Forward.call (directCall body) 3 (Forward.listSite h arrayProto args).2 outerId self args := by
  have allocated : place h args = some (Forward.listSite h arrayProto args) := by
    rw [place]
    simp only [small,guard,↓reduceIte]; rfl
  rw [reflect,allocated]
  exact Forward.reflectApply (m := directCall body) (fuel := 3) inert self
    (eligible := active) (i := outerId) rfl (h.node_allocate _) small

def ownership (h : Memory) (yes no : Text) : Option (List V) := do
  let self := Objects.Value.object contextId
  let (.normal a,t) ← methodCall own h self [.primitive (.text yes)] | none
  let (.normal b,_) ← reflect own t self [.primitive (.text no)] | none
  return [a,b]

def boundRealm (entry : Entry) (x other : Nat) : Memory :=
  ProxyForward.initial {} (fn functionProto "bound sum" 1) .absent entry
    (record x) (record other) plain [fn functionProto "sum" 2]

def sum : BoundForward.Call State := fun h i self args => do
  guard (i = baseId)
  let .object id := self | none
  let [a,b] := args | none
  let x ← readV h id (key "foo")
  let first ← CallbackScripts.add x a
  return (.normal (← CallbackScripts.add first b),h)

def captured (x : Nat) : BoundForward.Binding := ⟨baseId,.object contextId,[num x]⟩

def boundCall (x : Nat) : BoundForward.Call State := fun h i self args => do
  guard (i = targetId)
  (captured x).invoke sum h self args

theorem ignores {h t u : Memory} (x : Nat) (args : List V) (receiver : V)
    (first : ProxyForward.lookup "apply" h outerOwner = some (.normal none,t))
    (second : ProxyForward.lookup "apply" t handlerId = some (.normal none,u)) :
    Forward.call (directCall (boundCall x)) 3 h outerId receiver args =
      sum u baseId (.object contextId) (num x::args) := by
  rw [no_trap _ first second]; rfl

def totals (h : Memory) (x y z : Nat) : Option (List V) := do
  let (.normal a,t) ← Forward.call (directCall (boundCall x)) 3 h outerId .undef [num y] | none
  let (.normal b,_) ← methodCall (boundCall x) t (.object otherId) [num z] | none
  return [a,b]
end JsProof.Test262.ProxyDelegate
