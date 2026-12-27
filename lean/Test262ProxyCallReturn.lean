import Test262CallbackValue
import Test262ProxyCallInstructions

/-!
Execution of return expressions includes their ordinary object effects.
A descriptor or own-key array returned directly to an internal method
is kept in its unaliased form until the next conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Reply where
  | value (v : V)
  | descriptor (d : Option Descriptor)
  | keys (ks : List Key)
  deriving Repr

def freshResult (s : StoreState) (o : Object) : Reply × StoreState :=
  let (id,t) := s.fresh o
  (.value (.object id),t)

-- The only inherited Object.prototype names not modeled by ordinary
-- slots are excluded before using the ordinary HasProperty result.
def reserved (k : Key) : Bool :=
  ["constructor","__proto__","__defineGetter__","__defineSetter__",
   "__lookupGetter__","__lookupSetter__","hasOwnProperty","isPrototypeOf",
   "propertyIsEnumerable","toLocaleString","toString","valueOf"].any
   fun word => decide (k = key word)

def containsKey (o : Object) (k : Key) : Option Bool := do
  if (o.own k).isSome then return true
  if o.prototype.isNone then return false
  guard (o.prototype == some 0 && !reserved k)
  return false

def leave (f : Frame) : Exit → Option (Reply × StoreState)
  | .term a => do return (.value (← f.evaluate a),f.store)
  | .object => some (freshResult f.store dataObject)
  | .add field x y => do
    let .primitive (.number a) ← f.resolve x | none
    let .primitive (.number b) ← f.resolve y | none
    let z ← CallbackScripts.exactAdd a b
    return freshResult f.store (dataObject.put (key field) (.fresh (.primitive (.number z))))
  | .remove x prop => do
    let o ← f.target x
    let k ← toKey (← f.resolve prop)
    guard (!(o.own k).any (fun d => !d.configurable))
    return (.value (flag true),f.store.replace f.store.target (o.erase k))
  | .has prop x => do
    let o ← f.target x
    let k ← toKey (← f.resolve prop)
    return (.value (flag (← containsKey o k)),f.store)
  | .own x prop => do
    let o ← f.target x
    let k ← toKey (← f.resolve prop)
    return (.descriptor (o.own k),f.store)
  | .extensible x => do
    let o ← f.target x
    return (.value (flag o.extensible),f.store)
  | .prevent x => do
    let o ← f.target x
    let s := f.store
    return (.value (.object s.target),s.replace s.target {o with extensible := false})
  | .keys which x => do
    let o ← f.target x
    return (.keys (which.collect o o.ownKeys),f.store)
  | .construct x args => do
    let i ← f.owner x
    let .empty ← f.store.fn i | none
    let _ ← f.operands args
    -- A fresh instance has no own fields. Keep the unobservable
    -- constructor prototype opaque to subsequent descriptor conversions.
    let (parent,s) := f.store.fresh dataObject
    return freshResult s {prototype := some parent}

def ordinaryReply (s : StoreState) (op : Operation) (answer : V) : Option (V × StoreState) := do
  let o ← s.ordinary s.target
  let claimed := Properties.truthy answer
  match op with
  | .read k _ =>
    guard (Proxies.honorsRead answer (o.own k))
    return (answer,s)
  | .write k v _ =>
    guard (claimed && Proxies.honorsWrite v (o.own k))
    -- Assignment expressions evaluate to the right-hand side.
    return (v,s)
  | .has k =>
    guard (claimed || Proxies.honorsOwn o k none)
    return (flag claimed,s)
  | .remove k =>
    guard (claimed && Proxies.honorsOwn o k none)
    return (flag true,s)
  | .define k d =>
    guard (claimed && Integrity.Proxy.honorsDefine o k d)
    return (.object s.proxy,s)
  | .proto =>
    let base ← match answer with
      | .object i => some (some i)
      | .primitive .null => some none
      | _ => none
    guard (o.extensible || o.prototype == base)
    return (answer,s)
  | .reparent i =>
    guard (claimed && (o.extensible || o.prototype == some i))
    return (.object s.proxy,s)
  | .extensible =>
    guard (o.extensible == claimed)
    return (flag claimed,s)
  | .prevent =>
    guard (claimed && !o.extensible)
    return (.object s.proxy,s)
  | _ => none

def finish (s : StoreState) : Operation → Reply → Option (V × StoreState)
  | .apply ..,.value result => some (result,s)
  | .construct ..,.value (.object i) => some (.object i,s)
  | .own k,.descriptor d => do
    let obj ← s.ordinary s.target
    guard (Proxies.honorsOwn obj k d)
    let some desc := d | return (.undef,s)
    let fields := Properties.Fields.full desc
    guard (!fields.accessor)
    let (id,t) := s.fresh (descriptorObject fields)
    return (.object id,t)
  | .keys which,.keys ks => do
    let obj ← s.ordinary s.target
    guard (Proxies.honorsKeys obj ks)
    let vs := (which.collect obj ks).map fromKey
    let (id,t) := s.dense vs
    return (.object id,t)
  | op,.value answer => ordinaryReply s op answer
  | _,_ => none
end JsProof.Test262.ProxyCall
