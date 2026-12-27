import Test262DeleteRead

/-!
A no-argument derived construction uses its real newTarget for
instance allocation and binds this exactly once. An uninitialized
this instead raises the same kind of ReferenceError as in the
environment model without entering the base constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (constant require_eq)
open CompoundEnv (referenceError referenceMatch)
open AssignmentProperty (Layout declare)

def initial : World :=
  let (ctor,t) := ObjectBox.generated CompoundEnv.initial .undef
  put t "Test262Error" ctor

def thisName := "[[ThisBinding]]"

def current : Expression State := fun h =>
  match ObjectBox.lookup h thisName with
  | some v => some (.normal v,h)
  | none =>
    let (err,t) := referenceError h
    some (.throwValue err,t)

def operations (parent : Layout) (callee : ObjectId) :
    SuperCall.Ops World Unit ObjectId Unit ObjectId where
  lookup h := match h.node callee with
    | some {prototype := some fn,..} => (.ok fn,h)
    | _ => (.error (),h)
  arguments h := (.ok (),h)
  constructor fn := decide (fn = parent.ctor)
  typeError := ()
  construct h _ _ newTarget := match ObjectBox.read h newTarget (key "prototype") with
    | some (.object proto) =>
      let (obj,t) := h.allocate {prototype := some proto}
      (.ok obj,t)
    | _ => (.error (),h)
  bindThis h obj :=
    if (ObjectBox.lookup h thisName).isSome then (.error (),h)
    else (.ok (),put h thisName (.object obj))
  elements h _ := (.ok (),h)

def construct (parent child : Layout) (h : World) : Option (ObjectId × World) := do
  let (.normal id,t) := SuperCall.run (operations parent child.ctor) child.ctor h | none
  guard (decide (ObjectBox.lookup t thisName = some (.object id)))
  let obj ← t.node id
  guard (decide (obj.prototype = some child.prototype))
  return (id,t)

theorem constructed {parent child : Layout} {h t : World} {id : ObjectId}
    (ok : construct parent child h = some (id,t)) :
    SuperCall.Evaluates (operations parent child.ctor) child.ctor h (.normal id,t) ∧
    current t = some (.normal (.object id),t) ∧
    ∃ obj, t.node id = some obj ∧ obj.prototype = some child.prototype := by
  unfold construct at ok
  cases ran : SuperCall.run (operations parent child.ctor) child.ctor h with
  | mk result u =>
    rw [ran] at ok
    cases result <;> try cases ok
    obtain ⟨_,stored,ok⟩ := unpack ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨_,parent_,done⟩ := unpack ok
    cases done
    refine ⟨SuperCall.run_iff.mp ran,?_,_,node,of_decide_eq_true (guarded parent_)⟩
    rw [current,of_decide_eq_true (guarded stored)]

def objectLayout : Layout := ⟨ObjectBox.Brand.ordinary.ctor,ObjectBox.Brand.ordinary.prototype⟩

def installMethod (h : World) (home : ObjectId) : Option (ObjectId × World) := do
  let o ← h.node home
  let (fn,t) := h.allocate (ObjectBox.functionObject 0)
  return (fn,t.setNode home (o.put (key "method") (.data (.object fn) true false true)))

def enterMethod : Option (ObjectId × ObjectId × World) := do
  let (parent,h) := declare initial none
  let (before,h) ← installMethod h parent.prototype
  let (child,h) := declare h (some parent)
  let (after,h) ← installMethod h child.prototype
  let (obj,h) ← construct parent child h
  guard (decide (ObjectBox.read h obj (key "method") = some (.object after)))
  guard (decide (ObjectBox.read h parent.prototype (key "method") = some (.object before)))
  return (child.prototype,obj,h)

theorem uninitialized {h : World} (fresh : ObjectBox.lookup h thisName = none) :
    current h = some (.throwValue (referenceError h).1,(referenceError h).2) := by
  rw [current,fresh]

theorem no_this_before_key {h : World} (fresh : ObjectBox.lookup h thisName = none)
    (hooks : Deletion.Hooks State Unit) (home : ObjectId) (index : Expression State) :
    Deletion.run hooks true (Deletion.superRef home current index) h =
      some (.throwValue (referenceError h).1,(referenceError h).2) :=
  Deletion.uninitialized (uninitialized fresh)
end JsProof.Test262.Delete
