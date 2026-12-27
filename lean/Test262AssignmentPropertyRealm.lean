import Test262AssignmentPropertyRead

/-!
The class graph observed by the two closed method calls. Ordinary
prototype chains suffice, including the explicit Object.setPrototypeOf
on the constructor of the static method. Getter-free chains are checked
on entry. Empty default constructors introduce no callbacks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentProperty
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Hooks Expression Raw)
open CompoundAccess (Base Expected KeyExpression ErrorKind constant matchError Matches)
open Objects.Assignment (Actions Executes)

inductive Scope where
  | ordinary (value : V)
  | method (home receiver : ObjectId)

def Scope.assign (strict : Bool) (hooks : Hooks State) (index rhs : Expression State) :
    Scope → Actions State Raw
  | .ordinary base => Objects.Assignment.Property.actions hooks strict (constant base) index rhs
  | .method home receiver => Objects.Assignment.Super.actions hooks home (.object receiver) index rhs

structure Layout where
  ctor : ObjectId
  prototype : ObjectId

def declare (h : World) (parent : Option Layout) : Layout × World :=
  let id := h.nodes.length
  let ctorParent := (parent.map Layout.ctor).getD ObjectBox.Brand.function.prototype
  let protoParent := (parent.map Layout.prototype).getD ObjectBox.Brand.ordinary.prototype
  let constructor := {(ObjectBox.functionObject 0) with prototype := some ctorParent}
  let cls := constructor.put (key "prototype") (.data (.object (id + 1)) false false false)
  let proto : Object := {prototype := some protoParent, properties :=
    [(key "constructor",.data (.object id) true false true)]}
  let t := (h.allocate cls).2
  (⟨id,id+1⟩,(t.allocate proto).2)

def methodObject : Object :=
  (ObjectBox.functionObject 0).put (key "name") (.data (str "m") false false true)

def install (h : World) (home : ObjectId) : Option (ObjectId × World) := do
  let obj ← h.node home
  let (method,t) := h.allocate methodObject
  return (method,t.setNode home (obj.put (key "m") (.data (.object method) true false true)))

def enter (h : World) (home receiver method : ObjectId) : Option (Scope × World) := do
  guard (decide (ObjectBox.read h receiver (key "m") = some (.object method)))
  guard (decide (h.node method = some methodObject))
  guard (decide (ObjectBox.read h home (key "m") = some (.object method)))
  return (.method home receiver,h)

def instanceMethod (h : World) : Option (Scope × World) := do
  let (parent,t) := declare h none
  let (child,u) := declare t (some parent)
  let (method,v) ← install u child.prototype
  let .object proto ← ObjectBox.read v child.ctor (key "prototype") | none
  let (obj,w) := v.allocate {prototype := some proto}
  enter w child.prototype obj method

def staticMethod (h : World) : Option (Scope × World) := do
  let (cls,t) := declare h none
  let (method,u) ← install t cls.ctor
  let (.normal value,w) ← Prototypes.objectSet Proxies.inert u (.object cls.ctor) (.primitive .null)
    | none
  guard (decide (value = .object cls.ctor))
  enter w cls.ctor cls.ctor method

theorem entered {h t : World} {home receiver fn : ObjectId} {scope : Scope}
    (ok : enter h home receiver fn = some (scope,t)) :
    t = h ∧ scope = .method home receiver ∧
    ObjectBox.read h receiver (key "m") = some (.object fn) ∧
    h.node fn = some methodObject ∧ ObjectBox.read h home (key "m") = some (.object fn) := by
  unfold enter at ok
  obtain ⟨_,first,ok⟩ := unpack ok
  obtain ⟨_,second,ok⟩ := unpack ok
  obtain ⟨_,third,done⟩ := unpack ok
  cases done
  exact ⟨rfl,rfl,of_decide_eq_true (guarded first),of_decide_eq_true (guarded second),
    of_decide_eq_true (guarded third)⟩

theorem static_call {h t : World} {scope : Scope}
    (ok : staticMethod h = some (scope,t)) :
    ∃ cls start fn u, declare h none = (cls,start) ∧ install start cls.ctor = some (fn,u) ∧
      Prototypes.objectSet Proxies.inert u (.object cls.ctor) (.primitive .null) =
        some (.normal (.object cls.ctor),t) ∧
      scope = .method cls.ctor cls.ctor ∧
      ObjectBox.read t cls.ctor (key "m") = some (.object fn) ∧ t.node fn = some methodObject := by
  unfold staticMethod at ok
  generalize start : declare h none = init at ok
  obtain ⟨cls,x⟩ := init
  obtain ⟨⟨fn,u⟩,ins,ok⟩ := unpack ok
  obtain ⟨⟨status,w⟩,set,ok⟩ := unpack ok
  cases status <;> try cases ok
  obtain ⟨_,eq,call⟩ := unpack ok
  obtain ⟨rfl,id,read,actual,_⟩ := entered call
  rw [of_decide_eq_true (guarded eq)] at set
  exact ⟨cls,x,_,_,rfl,ins,set,id,read,actual⟩
end JsProof.Test262.AssignmentProperty
