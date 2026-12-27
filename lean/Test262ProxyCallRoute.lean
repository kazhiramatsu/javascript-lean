import Test262ProxyCallFrame

/-!
Select a proxy internal method after evaluating the operands. Receiver
propagation is separate from the target and handler slots. The supported
ordinary receiver chain is exactly one hop, including arrays with holes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Operation where
  | read (k : Key) (receiver : ObjectId)
  | write (k : Key) (v : V) (receiver : ObjectId)
  | has (k : Key)
  | remove (k : Key)
  | define (k : Key) (d : Properties.Fields)
  | own (k : Key)
  | keys (which : Keys)
  | proto
  | reparent (base : ObjectId)
  | extensible | prevent
  | apply (context : V) (args : List V)
  | construct (args : List V) (newTarget : ObjectId)
  deriving Repr

def Operation.method : Operation → Method
  | .read .. => .get
  | .write .. => .set
  | .has .. => .has
  | .remove _ => .deleteProperty
  | .define .. => .defineProperty
  | .own _ => .getOwnPropertyDescriptor
  | .keys _ => .ownKeys
  | .proto => .getPrototypeOf
  | .reparent _ => .setPrototypeOf
  | .extensible => .isExtensible
  | .prevent => .preventExtensions
  | .apply .. => .apply
  | .construct .. => .construct

def reaches (s : StoreState) (i : ObjectId) (k : Key) : Bool :=
  if i == s.proxy then true else
    (s.data i).any fun o => (o.own k).isNone && o.prototype == some s.proxy

def StoreState.direct (s : StoreState) (x : String) : Option Unit := do
  guard ((← s.idOf x) == s.proxy)

def StoreState.receiver (s : StoreState) (x : String) (k : Key) : Option ObjectId := do
  let i ← s.idOf x
  guard (reaches s i k)
  return i

-- Conversion uses the shared ToPropertyDescriptor implementation on a
-- pristine own-data object whose only possible ancestor is Object.prototype.
def inert : Properties.Hooks Unit where
  call := fun _ _ _ h => (.typeError,h)
  callable := fun _ _ => false

def readFields (s : StoreState) (i : ObjectId) : Option Properties.Fields := do
  let o ← s.ordinary i
  guard (o.prototype.isNone || o.prototype == some 0)
  let (.normal d,_) ← Properties.toDescriptor inert s.heap 3 (.object i) | none
  guard (!d.accessor)
  return d

def route (s : StoreState) : Request → Option Operation
  | .read x link => do
    let k ← link.resolve s
    return .read k (← s.receiver x k)
  | .write x link v => do
    let k ← link.resolve s
    let z ← (topLevel s).evaluate v
    return .write k z (← s.receiver x k)
  | .has x link child => do
    let k ← link.resolve s
    if child then
      -- The freshly allocated, empty Object.create result has no
      -- visible identity and is not passed to [[HasProperty]].
      s.direct x
    else
      let _ ← s.receiver x k
      pure ()
    return .has k
  | .remove x link => do
    s.direct x
    return .remove (← link.resolve s)
  | .define x link descriptor => do
    s.direct x
    let k ← link.resolve s
    return .define k (← readFields s (← s.idOf descriptor))
  | .own x link => do
    s.direct x
    return .own (← link.resolve s)
  | .keys x which => do s.direct x; return .keys which
  | .proto x => do s.direct x; return .proto
  | .reparent x y => do
    s.direct x
    return .reparent (← s.idOf y)
  | .extensible x => do s.direct x; return .extensible
  | .prevent x => do s.direct x; return .prevent
  | .apply x context args => do
    s.direct x
    let f := topLevel s
    return .apply (← f.evaluate context) (← f.operands args)
  | .construct x args newTarget => do
    s.direct x
    let vs ← (topLevel s).operands args
    match newTarget with
    | none => return .construct vs s.proxy
    | some ctor =>
      let i ← s.idOf ctor
      guard (i == s.proxy || (s.fn i).isSome)
      return .construct vs i

-- In the .apply case p.call(...) first needs the inherited call
-- function. Only a plain single-method handler lacks a get trap.
def supports (w : World) (op : Operation) : Bool :=
  decide (op.method = w.active.method) &&
  match op with
  | .apply .. => !w.active.wrapped && (w.store.fn w.store.target).isSome
  | .construct .. => (w.store.fn w.store.target).isSome
  -- Object.keys also performs proxy.[[GetOwnProperty]] for string keys.
  -- A wrapped handler would throw via its non-overridden helper stub.
  | .keys .enumerable => !w.active.wrapped && (w.store.ordinary w.store.target).isSome
  | _ => (w.store.ordinary w.store.target).isSome

-- OrdinarySetPrototypeOf stops at an exotic [[GetPrototypeOf]]. It
-- does not invoke the proxy's getPrototypeOf trap to look further.
def attach (s : StoreState) (x y : String) : Option StoreState := do
  let i ← s.idOf x
  let o ← s.data i
  s.direct y
  guard (o.extensible || o.prototype == some s.proxy)
  return s.replace i {o with prototype := some s.proxy}
end JsProof.Test262.ProxyCall
