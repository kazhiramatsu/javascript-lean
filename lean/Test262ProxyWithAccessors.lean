import Test262ProxyWithEffects
import Test262ProxyWithSetup

/-!
Getter effects may change the binding between HasBinding and the later
GetBindingValue or SetMutableBinding. A nested literal getter closes over
the outer with environment. It may use global counters only after
establishing that no captured ordinary scope intercepts those names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def property (s : World) (i : ObjectId) (k : Key) : Option (Option Descriptor) := do
  if i == arrayMask then
    guard (decide (k = key "length"))
    return none
  let o ← s.ordinary i
  if let some hit := o.own k then return some hit
  if o.prototype == some arrayProto then
    guard ([key "length",key "foo",key "assert",unscopables].any fun p => decide (p = k))
    let proto ← s.heap.node arrayProto
    return proto.own k
  guard (o.prototype == some 0)
  return root.own k

def World.bump (s : World) (scope : Scope) (x : String) : Option World := do
  guard (s.lexicalClear scope x)
  let .primitive (.number n) ← s.global x | none
  let z ← CallbackScripts.exactAdd n (.ofNat 1)
  s.assign x (.primitive (.number z))

def World.remove (s : World) (scope : Scope) (owner x : String) : Option World := do
  guard (s.lexicalClear scope owner)
  let i ← s.idOf owner
  let _ ← s.ordinary i
  let (.normal _,heap) ← Properties.delete s.heap i (key x) | none
  return {s with heap}

def World.flip (s : World) (scope : Scope) (field toggle : String) : Option (V × World) := do
  guard (s.lexicalClear scope toggle)
  let value := flag (!Objects.Properties.truthy (← s.global toggle))
  let t ← s.assign toggle value
  let (i,t) := t.fresh (ProxyCall.dataObject.put (key field) (.fresh value))
  return (.object i,t)

def getter (owner : ObjectId) (k : Key) (c : Closure) : Eval V := do
  event (.getter owner k)
  match c.code with
  | .raises =>
    need ((← readWorld).lexicalClear c.scope "Test262Error")
    throwFault .getter
  | .count x =>
    alter fun s => s.bump c.scope x
    return .undef
  | .remove x base field =>
    alter fun s => s.bump c.scope x
    alter fun s => s.remove c.scope base field
    return .primitive .null
  | .flip x field toggle =>
    alter fun s => s.bump c.scope x
    action fun s => s.flip c.scope field toggle

def readProperty (owner : ObjectId) (k : Key) : Eval V := do
  let d ← inspectWorld fun s => property s owner k
  match d with
  | none => return .undef
  | some (.data v ..) => return v
  | some (.accessor none ..) => return .undef
  | some (.accessor (some id) ..) =>
    let c ← inspectWorld fun s => find id s.getters
    getter owner k c

def object (v : V) : Eval ObjectId :=
  match v with
  | .object i => pure i
  | _ => unsupported

def asInt (v : V) : Eval Number :=
  match v with
  | .primitive (.number n) => pure n
  | _ => unsupported

def add (left right : V) : Eval V := do
  let a ← asInt left
  let b ← asInt right
  return .primitive (.number (← demand (CallbackScripts.exactAdd a b)))
end JsProof.Test262.ProxyWith
