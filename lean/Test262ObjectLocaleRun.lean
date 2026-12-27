import Test262ObjectLocaleRealm

/-!
Run method extraction and invocation separately, retaining callback state.
The helper follows the four-argument verifyNotWritable branch and uses
its supplied function object as a write probe.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def patch (h : World) : Patch → Option World
  | .getter x => do
    let (id,t) := closure h (.getter x)
    let attr := blank.put (key "get") (.fresh (.object id))
    let (i,u) := t.allocate attr
    let (.normal (.object target),r) ← Objects.Properties.defineProperty .object ⟨call,callable⟩
      u u.nodes.length (.object booleanId) stringKey (.object i) | none
    guard (decide (target = booleanId))
    return r
  | p => do
    let (v,t) := match p with
      | .primitive v => (v,h)
      | _ =>
        let (id,t) := closure h .method
        (.object id,t)
    let (.normal true,u) ← Objects.set call t booleanId stringKey v (.object booleanId)
      t.nodes.length | none
    return u

def ready (h : World) : Bool :=
  (h.node objectId).any fun o =>
    decide (o.own localeKey = some (.data (.object localeId) true false true))

def receiver (h : World) : Receiver → V × World
  | .base => (.object objectId,h)
  | .blank => (.object h.nodes.length,(h.allocate blank).2)
  | .boolean b => (flag b,h)
  | .explicit v => (v,h)

def methodCall (h : World) (locale : Bool) (source : Receiver) : ResultOf := do
  guard (ready h)
  let (v,t) := receiver h source
  if let .explicit _ := source then
    guard locale
    return ← Invocation.locale inner t v
  Invocation.invoke outer t v (if locale then localeKey else stringKey) []

def read (h : World) (k : Key) : Option (V × World) := do
  guard (ready h)
  let (.normal v,t) ← get h localeId k (.object localeId) | none
  return (v,t)

def evaluate (h : World) : Expr → Option (V × World)
  | .literal v => some (v,h)
  | .slot x => do return (← lookup h x,h)
  | .call locale source => do
    let (.normal v,t) ← methodCall h locale source | none
    return (v,t)
  | .kind => do
    guard (ready h)
    return (typeof h (.object localeId),h)
  | .length => read h lengthKey
  | .prototype => read h (key "prototype")

def query (h : World) (p : Probe) : Option (Bool × World) := do
  guard (ready h)
  let o ← h.node localeId
  match p with
  | .own => return ((o.own lengthKey).isSome,h)
  | .enumerable => return ((o.own lengthKey).any Descriptor.enumerable,h)
  | .remove =>
    let (.normal true,t) ← Properties.delete h localeId lengthKey | none
    return (true,t)

def hidden (o : Object) (k : Key) := !((o.own k).any Descriptor.enumerable)

def quiet (h : World) : Nat → Option ObjectId → Bool
  | _,none => true
  | 0,some _ => false
  | fuel+1,some i =>
    match h.node i with
    | none => false
    | some o => o.ownKeys.all (hidden o) && quiet h fuel o.prototype

def frozen (h : World) (trial : V) : Bool :=
  match (h.node localeId).bind (fun o => o.own lengthKey) with
  | some (.data old false false true) => decide (old ≠ trial)
  | _ => false

def verify (h : World) (result : Text) : Option World := do
  guard (ready h)
  let (id,t) := closure h (.trial result)
  guard (frozen t (.object id))
  return record t (.checkedWritable id)

def prepare (h : World) : Command → Option World
  | .save x | .loop x => reserve h x
  | _ => some h

def phase (h : World) : Command → Option World
  | .update m => patch h m
  | .same x y => do
    let (v,t) ← evaluate h x
    let (w,u) ← evaluate t y
    guard (Properties.same v w)
    return record u (.same v w)
  | .throws input => do
    let (.typeError,t) ← methodCall h true input | none
    return record t .rejected
  | .check expected p => do
    let (v,t) ← query h p
    guard (decide (v = expected))
    return record t (.test expected)
  | .save x => do
    let (v,t) ← read h lengthKey
    put t x v
  | .loop _ => do
    guard (ready h && quiet h h.nodes.length (some localeId))
    return h
  | .verify result => verify h result

def step (h : World) (c : Command) : Option World := do
  let t ← phase h c
  guard (decide (t.extra.invalid = false))
  return t

def process (next : World → Command → Option World) (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do process next (← next h c) cs

def Program.run (strict : Bool) (p : Program) : Option World := do
  process step (← process prepare (initial strict) p.commands) p.commands

def Program.check (helper strict : Bool) (p : Program) :=
  p.commands.any Command.observes && decide (p.commands.any Command.helper = helper) &&
    (p.run strict).isSome
end JsProof.Test262.ObjectLocale
