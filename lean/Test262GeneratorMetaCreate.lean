import Test262GeneratorMetaRealm
import Test262CallbackValue

/-!
Ordinary, concise and generator function creation are different
operations. Generator calls use the *current* prototype and allocate a
suspended instance. The body effects occur at first next.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

def prototypeObject : Object := { prototype := some generatorProto }

def generatorObject (p : ObjectId) (name : String) (code : Code) :=
  fn generatorBase name code.parameters.length [link p true]

def World.generator (h : World) (name : String) (code : Code) : ObjectId × World :=
  let (p,t) := h.fresh .instanceProto prototypeObject
  t.fresh (.generator code) (generatorObject p name code)

def World.ordinary (h : World) (name : String) : ObjectId × World :=
  let (p,t) := h.fresh .plain {prototype := some objectProto,properties :=
    [hidden "constructor" (.object (h.heap.nodes.length+1)) true]}
  t.fresh .ordinary (fn functionProto name 0 [link p true])

def World.member (h : World) (x : String) : Field → Option (V × World)
  | .reference y => do return (← h.read y,h)
  | .method true =>
    let (i,t) := h.generator x {}
    some (.object i,t)
  | .method false =>
    let (i,t) := h.fresh .method (fn functionProto x 0)
    some (.object i,t)

def World.literal (h : World) : Option (String × Field) → Option (V × World)
  | none =>
    let (i,t) := h.fresh .plain {prototype := some objectProto}
    some (.object i,t)
  | some (k,field) => do
    let (v,t) ← h.member k field
    let (i,u) := t.fresh .plain {prototype := some objectProto, properties := [(key k,.fresh v)]}
    return (.object i,u)

def World.dynamic (h : World) (args : List Datum) : Option (V × World) := do
  let code ← Dynamic.compile args
  let (i,t) := h.generator "anonymous" code
  return (.object i,t)

def World.change (h : World) (f : ObjectId) (d : Datum) : Option World := do
  let .generator _ := h.role f | none
  let o ← h.heap.node f
  let .data _ true false false ← o.own (key "prototype") | none
  return {h with heap := h.heap.setNode f (o.put (key "prototype") (.data (.primitive d) true false false))}

def currentPrototype : V → ObjectId
  | .object i => i
  | _ => generatorProto

def World.beginCall (h : World) (f : ObjectId) (frame : Frame) : Option (V × World) := do
  let v ← h.data f (key "prototype")
  if let .capture _ := frame.code.body then guard frame.receiver.isSome
  let (i,t) := h.fresh (.iterator (.start frame)) {prototype := some (currentPrototype v)}
  return (.object i,t)

def formal (x : String) : List String → List Datum → Option Datum
  | [],_ => none
  | y::ys,args =>
    if x = y then some (args.head?.getD .undef)
    else formal x ys args.tail

def Frame.argument (f : Frame) (x : String) := formal x f.code.parameters f.args

def runBody (h : World) (f : Frame) : Option (Option V × World) := do
  match f.code.body with
  | .empty => return (none,h)
  | .capture dst =>
    let receiver ← f.receiver
    return (none,← h.assign dst (.object receiver))
  | .discard x =>
    let _ ← f.argument x
    return (none,h)
  | .yieldNumber n => return (some (num n),h)
  | .yieldSum x y =>
    let .number a ← f.argument x | none
    let .number b ← f.argument y | none
    return (some (.primitive (.number (← CallbackScripts.exactAdd a b))),h)

def resultObject (value : V) (done : Bool) : Object :=
  { prototype := some objectProto
    properties := [(key "value",.fresh value),(key "done",.fresh (flag done))] }

def reply (h : World) (i : ObjectId) (v : Option V) : V × World :=
  let t := h.mark i (.iterator (if v.isSome then .suspended else .done))
  let (j,u) := t.fresh .plain (resultObject (v.getD .undef) v.isNone)
  (.object j,u)

def resume (h : World) (i : ObjectId) : Option (V × World) := do
  match ← h.validator (.object i) with
  | .start f =>
    let (v,t) ← runBody h f
    return reply t i v
  | .suspended | .done => return reply h i none

def World.apply (h : World) (id : ObjectId) (receiver : Option ObjectId)
    (args : List Datum) : Option (V × World) := do
  match h.role id with
  | .generatorCtor => h.dynamic args
  | .generator c => h.beginCall id ⟨c,receiver,args⟩
  | .request .next => resume h (← receiver)
  | _ => none
end JsProof.Test262.GeneratorMeta
