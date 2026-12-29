import Test262IteratorAdaptCore

/-! Class construction distinguishes ordinary classes and classes
extending Iterator. The presence of an identity @@iterator method
is independent of that inheritance choice. The next method stays
dormant throughout Iterator.from. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorAdapt
open Objects
open GeneratorMeta (V key)
open IteratorTrace (Memory Cell root)
open IteratorPlan (iterCtor iterProto hidden)
open IteratorShape (functionProto ordinaryFunction)
open IteratorFrom (Env initial)
open IteratorStream (iteratorKey listProto)
open Keyed.Constructor (nextKey)

structure ClassSpec where
  derived : Bool
  identity : Bool
  counter : Bool
  deriving Repr, Lean.ToExpr

def defineClass (h : Memory) (derived : Bool) : Option (ObjectId × Memory) :=
  if derived then IteratorShape.derive h
  else some (IteratorShape.makeClass h ⟨functionProto,some root⟩)

def instantiate (h : Memory) (cls : ObjectId) (derived : Bool) : Option (ObjectId × Memory) := do
  if derived then
    let (.normal (.object i),t) ← IteratorShape.construct h (some cls) | none
    return (i,t)
  IteratorTrace.instanceOf h cls

theorem instantiated {h cls d i t} (ok : instantiate h cls d = some (i,t)) :
    ∃ p, (∀ (op : Calls Cell), Get op h cls (key "prototype") (.object cls) h.nodes.length
      (.normal (.object p),h)) ∧ h.node i = none ∧ t.node i = some {prototype := some p} := by
  cases d with
  | false =>
    obtain ⟨p,read,fresh,node⟩ := IteratorTrace.instanceOf_fresh ok
    exact ⟨p,IteratorPlan.static_get read,fresh,node⟩
  | true =>
    obtain ⟨⟨tag,z⟩,call,eq⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object i =>
        cases eq
        obtain ⟨target,p,same,_,read,fresh,node⟩ := IteratorShape.fresh call
        cases same
        exact ⟨p,read,fresh,node⟩
      | _ => cases eq
    | _ => cases eq

structure Source where
  heap : Memory
  receiver : ObjectId
  env : Env := {}

def install (h : Memory) (p : ObjectId) (obj : Object) (identity : Bool) :
    Memory × Option ObjectId :=
  let (symbol,h) := if identity then
      let (i,t) := h.allocate ordinaryFunction
      (some i,t)
    else (none,h)
  let methods := match symbol with
    | some i => obj.put iteratorKey (hidden i)
    | none => obj
  let (next,t) := h.allocate ordinaryFunction
  (t.setNode p (methods.put nextKey (hidden next)),symbol)

def source (spec : ClassSpec) : Option Source := do
  let (cls,t) ← defineClass initial spec.derived
  let parent ← IteratorShape.readPrototype t cls
  let proto ← t.node parent
  let (u,symbol) := install t parent proto spec.identity
  let (id,h) ← instantiate u cls spec.derived
  let env := match symbol with
    | some i => IteratorFrom.one i (.answer (.object id))
    | none => ({} : Env)
  if spec.counter then
    let obj ← h.node id
    let ready := obj.put (key "value") (.fresh (.primitive (.number (.ofNat 0))))
    return ⟨h.setNode id ready,id,env⟩
  return ⟨h,id,env⟩

def arraySource (h : Memory) (items : List Nat) : Option Source := do
  let values := items.map (fun n => Values.Datum.number (.ofNat n))
  let (.object i,t) := IteratorStream.create h listProto values | none
  return ⟨t,i,{}⟩

def adapt (s : Source) := convert (IteratorFrom.hooks s.env) s.heap (.object s.receiver)

end JsProof.Test262.IteratorAdapt
