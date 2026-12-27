import Test262ProxyWithAccessors

/-!
Lookup, callback and invariant failures are distinct. Logging traps
forward only the exact reflected operation. Ordinary writes through a
proxy receiver re-enter GetOwnProperty and DefineOwnProperty.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def actual (i : ObjectId) : Eval ObjectId := do
  match find i (← readWorld).wrappers with
  | none => return i
  | some link =>
    if link.off then throwFault .revoked else return link.target

def label : Key → Option Text
  | .string s => some s
  | .symbol 0 => some (GeneratorMeta.ascii "Symbol(Symbol.unscopables)")
  | _ => none

def World.capture (s : World) (link : Wrapper) (k : Key) (sink : String)
    (which : Capture) : Option World :=
  s.assign sink (match which with
    | .handler => .object link.handler
    | .target => .object link.target
    | .prop => if let .string s := k then .primitive (.text s) else .symbol 0)

def saveAll (link : Wrapper) (k : Key) : List (String × Capture) → Eval Unit
  | [] => pure ()
  | (x,v)::rest => do
    alter fun s => s.capture link k x v
    saveAll link k rest

def Has.active (h : Has) (k : Key) : Bool :=
  match h.condition with
  | none => true
  | some (yes,t) => decide (k = Key.string t) == yes

def custom (h : Has) (link : Wrapper) (k : Key) : Eval (Option V) := do
  saveAll link k h.captures
  if !h.active k then return some .undef
  match h.outcome with
  | .raises => throwFault .callback
  | .returns v => return some v

def notify (i : ObjectId) (m : Method) (k : Key) : Eval (Option V) := do
  let some link := find i (← readWorld).wrappers | return none
  if link.off then return ← throwFault .revoked
  let h ← inspectWorld fun s => find link.handler s.handlers
  match h with
  | .empty => return none
  | .invalid =>
    if let .has := m then throwFault .nonCallable else return none
  | .custom fn =>
    if let .has := m then
      event (.trap m i link.handler link.target k)
      custom fn link k
    else return none
  | .reflect methods =>
    let some entry := methods.find? (fun p => decide (p.method = m)) |
      throwFault (.forbidden m)
    event (.trap m i link.handler link.target k)
    let text ← demand (label k)
    alter fun s => s.push entry.log (entry.title ++ text)
    return none

def hasProperty (i : ObjectId) (x : String) : Eval Bool := do
  let k := key x
  let target ← actual i
  let answer ← notify i .has k
  match answer with
  | none => return (← inspectWorld fun s => property s target k).isSome
  | some v =>
    if Objects.Properties.truthy v then return true
    let o ← inspectWorld fun s => s.ordinary target
    if Objects.Proxies.honorsOwn o k none then return false
    throwFault .invariant

def forward (i : ObjectId) (m : Method) (k : Key) : Eval Unit := do
  let .none ← notify i m k | unsupported
  return ()

def get (i : ObjectId) (k : Key) : Eval V := do
  let target ← actual i
  forward i .get k
  let v ← readProperty target k
  if i != target then
    let o ← inspectWorld fun s => s.ordinary target
    need (Objects.Proxies.honorsRead v (o.own k))
  return v

def patch (o : Object) (k : Key) (v : V) : Option Fields :=
  match o.own k with
  | none => some (.full (.fresh v))
  | some (.data _ true ..) => some {value := some v}
  | _ => none

def set (i : ObjectId) (x : String) (v : V) : Eval Unit := do
  let k := key x
  let target ← actual i
  forward i .set k
  let o ← inspectWorld fun s => s.ordinary target
  need (o.prototype == some 0)
  let d ← demand (patch o k v)
  forward i .own k
  need (Objects.Proxies.honorsOwn o k (o.own k))
  forward i .define k
  let next ← demand (Objects.Properties.validate o.extensible (o.own k) d)
  let after := o.put k next
  need (Objects.Integrity.Proxy.honorsDefine after k d && Objects.Proxies.honorsWrite v (some next))
  writeWorld ((← readWorld).replace target after)
end JsProof.Test262.ProxyWith
