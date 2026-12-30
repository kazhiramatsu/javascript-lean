import Test262SmPromiseMetaRealm
import ObjectDefineOwn

/-!
Realm-local and borrowed then. A borrowed intrinsic supplies its own fallback, but an inherited local constructor and its species getter choose the actual constructor. The alternative path replaces the getter with a data descriptor after resolving the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

inductive Route where
  | custom
  | borrowed
  deriving Repr, Lean.ToExpr

def initial := SmPromiseMeta.world

def first := initial.fresh .plain {prototype := some proto}
def fakePrototype : ObjectId := 28
def fake : ObjectId := 29
def fakeBody := fn functionProto "FakeCtor" 1 [link fakePrototype true]
def prepared : World :=
  let (_,h) := first.2.fresh .plain {prototype := some objectProto, properties := [hidden "constructor" (.object fake) true]}
  (h.fresh .ordinary fakeBody).2

def speciesFields : Properties.Fields := {value := some (.object fake)}
def switched := SmPromiseMeta.constructorObject.put speciesKey (.data (.object fake) false false true)

def customRealm : World := {prepared with heap := prepared.heap.setNode ctor switched}

def CustomProperties : Prop :=
    Get access initial.heap ctor (key "resolve") (.object ctor) 1 (.normal (.object 24),initial.heap) ∧
    prepared.heap.node first.1 = some {prototype := some proto} ∧
    prepared.heap.node ctor = some SmPromiseMeta.constructorObject ∧
    Properties.Applied SmPromiseMeta.constructorObject speciesKey speciesFields switched ∧
    customRealm.heap.node ctor = some switched ∧
    switched.own speciesKey = some (.data (.object fake) false false true) ∧
    customRealm.heap.node fake = some fakeBody

theorem custom_properties : CustomProperties :=
  ⟨get_iff.mpr rfl,rfl,rfl,Properties.define_iff.mp rfl,rfl,rfl,rfl⟩

-- A second intrinsic family is fresh. We project its callable then and
-- constructor slots, not any host-provided helpers or unrelated methods.
def remoteFunction : ObjectId := 27
def remoteCtor : ObjectId := 28
def remotePrototype : ObjectId := 29
def remoteThen : ObjectId := 30

def pair : World :=
  let (_,w) := initial.fresh .builtIn {}
  let (_,w) := w.fresh .ctor (fn remoteFunction "Promise" 1 [link remotePrototype false])
  let (_,w) := w.fresh .plain {properties := [hidden "constructor" (.object remoteCtor) true,
    hidden "then" (.object remoteThen) true]}
  (w.fresh .builtIn (fn remoteFunction "then" 2)).2

def borrowedPrototype := prototypeObject.put (key "then") (.data (.object remoteThen) true false true)
def replaced : World := {pair with heap := pair.heap.setNode proto borrowedPrototype}
def second := replaced.fresh .plain {prototype := some proto}

def ForeignProperties : Prop :=
    remoteCtor ≠ ctor ∧ remotePrototype ≠ proto ∧ remoteThen ≠ PromiseSurface.Method.chain.id ∧
    Get access pair.heap remoteCtor (key "prototype") (.object remoteCtor) 1
      (.normal (.object remotePrototype),pair.heap) ∧
    Get access pair.heap remotePrototype (key "then") (.object remotePrototype) 1
      (.normal (.object remoteThen),pair.heap) ∧
    Set access pair.heap proto (key "then") (.object remoteThen) (.object proto) 1
      (.normal true,replaced.heap) ∧
    second.2.heap.node second.1 = some {prototype := some proto}

theorem foreign_properties : ForeignProperties :=
  ⟨by decide,by decide,by decide,get_iff.mpr rfl,get_iff.mpr rfl,set_iff.mpr rfl,rfl⟩

def Route.realm : Route → World
  | .custom => customRealm
  | .borrowed => second.2

def Route.source : Route → ObjectId
  | .custom => first.1
  | .borrowed => second.1

def Route.method : Route → ObjectId
  | .custom => PromiseSurface.Method.chain.id
  | .borrowed => remoteThen

def Route.fallback : Route → ObjectId
  | .custom => ctor
  | .borrowed => remoteCtor

def Route.actual : Route → ObjectId
  | .custom => fake
  | .borrowed => ctor

def select (w : World) (fallback : ObjectId) : V → Option ObjectId
  | .primitive .undef | .primitive .null => some fallback
  | .object id => if (w.role id).constructible then some id else none
  | _ => none

structure Selection (r : Route) : Prop where
  method : Get access r.realm.heap r.source (key "then") (.object r.source) 2
    (.normal (.object r.method),r.realm.heap)
  callable : (r.realm.role r.method).callable = true
  constructorRead : Get access r.realm.heap r.source (key "constructor") (.object r.source) 2
    (.normal (.object ctor),r.realm.heap)
  species : Get access r.realm.heap ctor speciesKey (.object ctor) 1
    (.normal (.object r.actual),r.realm.heap)
  chosen : select r.realm r.fallback (.object r.actual) = some r.actual
  constructible : (r.realm.role r.actual).constructible = true
  overrides : r.actual ≠ r.fallback

theorem selection (r : Route) : Selection r := by
  cases r <;> exact ⟨get_iff.mpr rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl,by decide⟩

theorem default_only (r : Route) :
    select r.realm r.fallback .undef = some r.fallback ∧
    select r.realm r.fallback (.primitive .null) = some r.fallback ∧
    select r.realm r.fallback (.object r.method) = none := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

def Route.inherited : Route → ObjectId
  | .custom => fakePrototype
  | .borrowed => proto

def Route.result (r : Route) := r.realm.fresh .plain {prototype := some r.inherited}

def Receiver (r : Route) : Prop :=
    Get access r.realm.heap r.actual (key "prototype") (.object r.actual) 1
      (.normal (.object r.inherited),r.realm.heap) ∧
    r.realm.heap.node r.result.1 = none ∧
    r.result.2.heap.node r.result.1 = some {prototype := some r.inherited} ∧
    r.source ≠ r.result.1 ∧ r.inherited ≠ remotePrototype

theorem receiver (r : Route) : Receiver r := by
  cases r <;> exact ⟨get_iff.mpr rfl,rfl,rfl,by decide,by decide⟩

end JsProof.Test262.SmPromiseReaction
