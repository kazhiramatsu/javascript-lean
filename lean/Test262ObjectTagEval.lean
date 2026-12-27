import Test262ObjectTagValues

/-!
Evaluate each expression before invoking the identified method. Only
positive reads on explicitly represented built-ins and the modeled
ordinary toString path are admitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def intrinsic (h : World) : Option V := do
  let o ← h.node Brand.ordinary.prototype
  let some (.data (.object id) ..) := o.own (key "toString") | none
  guard (id == stringMethod)
  return .object id

def transparent (h : World) (i : ObjectId) : Nat → Option ObjectId
  | 0 => none
  | n+1 => do
    match link h i with
    | .revoked => none
    | .ordinary => return i
    | .live target owner =>
      let o ← h.node owner
      guard ((o.own (key "get")).isNone && decide (o.prototype = objectParent))
      let proto ← h.node Brand.ordinary.prototype
      guard ((proto.own (key "get")).isNone)
      transparent h target n

def accessible (h : World) (i : ObjectId) : Field → Bool
  | .proxy => h.extra.handles.contains i
  | .constructor =>
    match shape h i with
    | .lambda .generator | .lambda .asyncFn => true
    | _ => false
  | .prototype =>
    i == generatorConstructor || i == asyncConstructor || decide (shape h i = .lambda .generator)

def field (h : World) (i : ObjectId) (k : Field) : Option (V × World) := do
  let actual ← transparent h i h.nodes.length
  guard (accessible h actual k)
  let (.normal v,t) ← ops.get h i (key k.name) (.object i) | none
  return (v,t)

def evaluate (h : World) : Expr → Option (V × World)
  | .literal v => some (v,h)
  | .slot x => do return (← lookup h x,h)
  | .prototype n => some (.object n.prototype,h)
  | .math => some (.object ObjectLineage.mathId,h)
  | .json => some (.object ObjectLineage.jsonId,h)
  | .intrinsic => do return (← intrinsic h,h)
  | .tagSymbol => some (.symbol 0,h)
  | .blank => some (allocate h ordinary)
  | .emptyArray => some (fresh h .array)
  | .regexp => some (fresh h .regexp)
  | .arguments => some (allocate h ordinary .args)
  | .function fn => some (lambda h fn)
  | .withMethod _ =>
    let (fn,t) := lambda h .ordinary
    some (allocate t (ordinary.put (key "toString") (.fresh fn)))
  | .poisoned => poisoned h
  | .build newTarget n none => construct h newTarget n none
  | .build newTarget n (some arg) => do
    let (v,t) ← evaluate h arg
    construct t newTarget n (some v)
  | .proxy target => do
    let (.object id,t) ← evaluate h target | none
    return newProxy t id false none
  | .revocable target duringGet => do
    let (.object id,t) ← evaluate h target | none
    return newProxy t id true duringGet
  | .ownParent input => do
    let (.object id,t) ← evaluate h input | none
    guard (decide (link t id = .ordinary))
    let (.normal v,u) ← Lineage.objectGet realm t (.object id) | none
    return (v,u)
  | .field input k => do
    let (.object id,t) ← evaluate h input | none
    field t id k
  | .generator x => generator h x
  | .iterator input => do
    let (v,t) ← evaluate h input
    iterate t v

def direct (h : World) (id : ObjectId) : Bool :=
  if id == Brand.ordinary.prototype then true
  else id ≥ initial.nodes.length && decide (shape h id = .plain) &&
    (h.node id).any (fun o => decide (o.prototype = objectParent))

def Call.inputs (action : Call) (h : World) : Option (V × World) := do
  match action.method with
  | .direct =>
    let (.object i,t) ← evaluate h action.receiver | none
    guard (direct t i)
    let (.normal (.object fn),u) ← Objects.get call t i (key "toString") (.object i)
      t.nodes.length | none
    guard (fn == stringMethod)
    return (.object i,u)
  | .builtin =>
    let _ ← intrinsic h
    evaluate h action.receiver
  | .alias x =>
    let .object fn ← lookup h x | none
    guard (fn == stringMethod)
    evaluate h action.receiver

def Call.run (action : Call) (h : World) : ResultOf := do
  let (receiver,t) ← action.inputs h
  let (r,u) ← Tagging.run ops t receiver
  return (r,record u (.tag receiver r))

def ownPrototype (h : World) : Option V := do
  let .object id ← intrinsic h | none
  let f ← h.node id
  return flag (f.own (key "prototype")).isSome

def Term.normal (h : World) : Term → Option (V × World)
  | .invoke action => do
    let (.normal v,t) ← action.run h | none
    return (v,t)
  | .value v => evaluate h v
  | .hasPrototype => do return (← ownPrototype h,h)

def Attribute.write (h : World) (id : ObjectId) (config : Option Bool) : Attribute → Option World
  | .data expr => do
    let (v,t) ← evaluate h expr
    install t id config false v
  | .getter body => do
    let (fn,t) := closure h (.getter body)
    install t id config true (.object fn)
end JsProof.Test262.ObjectTag
