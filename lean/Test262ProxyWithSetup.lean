import Test262ProxyWithState

/-!
The handler belongs to its own global binding. Revocation, ordinary
descriptor edits and the two unscopables write forms preserve aliases.
Only an actual getter installation introduces an accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace World

def source (s : World) : Source → Option (ObjectId × World)
  | .name x => do return (← s.idOf x,s)
  | .literal obj => s.literal [] obj

def register (s : World) (h : Handler) : Option (ObjectId × World) := do
  if let .reflect _ := h then guard (decide (s.helper = .logging))
  let (i,t) := s.fresh {}
  return (i,{t with handlers := (i,h)::t.handlers})

def handler (s : World) : Registration → Option (ObjectId × World)
  | .inline h => s.register h
  | .use x => do
    let i ← s.idOf x
    let _ ← find i s.handlers
    return (i,s)

def wrap (s : World) (revocable : Bool) (a : Source) (h : Registration) :
    Option (ObjectId × World) := do
  let (target,t) ← s.source a
  let _ ← t.ordinary target
  let (handler,t) ← t.handler h
  let (proxy,t) := t.fresh {}
  let t := {t with wrappers := (proxy,{target,handler})::t.wrappers}
  if revocable then
    let (r,s) := t.fresh {}
    return (r,{s with records := (r,proxy)::s.records})
  return (proxy,t)

def revoke (s : World) (x : String) : Option World := do
  let p ← find (← s.idOf x) s.records
  let slot ← find p s.wrappers
  return {s with wrappers := (p,{slot with off := true})::s.wrappers}

def initial (s : World) : Init → Option (V × World)
  | .atom v => s.raw [] v
  | .literal obj => do
    let (i,t) ← s.literal [] obj
    return (.object i,t)
  | .array =>
    let (i,t) := s.array
    some (.object i,t)
  | .arrayChild =>
    let (i,t) := s.fresh {prototype := some arrayProto}
    some (.object i,t)
  | .handler h => do
    let (i,t) ← s.register h
    return (.object i,t)
  | .proxy revocable a h => do
    let (i,t) ← s.wrap revocable a h
    return (.object i,t)

def declare (s : World) (xs : List String) (init : Option Init) : Option World := do
  let t ← s.reserve xs
  let some value := init | return t
  let x ← xs.getLast?
  let (r,t) ← t.initial value
  t.assign x r

def define (s : World) (x : String) (k : Key) (d : Fields) : Option World := do
  let i ← s.idOf x
  let o ← s.ordinary i
  let next ← Objects.Properties.validate o.extensible (o.own k) d
  return s.replace i (o.put k next)

def prevent (s : World) (x : String) : Option World := do
  let i ← s.idOf x
  let o ← s.ordinary i
  return s.replace i {o with extensible := false}

def nested (s : World) (i : ObjectId) : Option ObjectId := do
  let o ← s.ordinary i
  let .data (.object child) .. ← o.own unscopables | none
  return child

def install (s : World) (x : String) (nested : Option Key) (g : Getter) : Option World := do
  let owner ← s.idOf x
  match nested with
  | none => s.addGetter owner unscopables [] g false
  | some k => s.addGetter (← s.nested owner) k [] g false

def writePlain (s : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  let o ← s.ordinary i
  guard (o.prototype == some 0)
  match o.own k with
  | none =>
    guard o.extensible
    return s.replace i (o.put k (.fresh v))
  | some (.data _ true e c) => return s.replace i (o.put k (.data v true e c))
  | _ => none

def mask (s : World) (x : String) (v : Init) : Option World := do
  let owner ← s.idOf x
  let (z,t) ← s.initial v
  t.writePlain owner unscopables z

def changeMask (s : World) (x k : String) (a : Atom) : Option World := do
  let child ← s.nested (← s.idOf x)
  let (z,t) ← s.raw [] a
  t.writePlain child (key k) z

end World
end JsProof.Test262.ProxyWith
