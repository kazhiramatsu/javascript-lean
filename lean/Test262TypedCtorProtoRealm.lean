import Test262TypedCtorProtoRead
import Test262TypedArrayIndexRealmName
import ObjectDefineOwn

/-!
One compact realm projection per helper visit. The two concrete
constructor/prototype pairs have disjoint identities even when their
names match. The new target's realm is attached before its prototype
is overwritten. A bound target instead receives its own accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorProto
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Visits)
open KeyedTable.Read (take word text Reader Atom)
open Assignments (ascii)
open TypedCallback.Read (binding raises simple same finish)
open ConstructorRealm (protoKey Realm)
open TypedArrays.Construction (Argument Geometry Constructs)

abbrev World := Heap Unit

def localRealm : Realm := ⟨0,2⟩
def remoteRealm : Realm := ⟨5,6⟩
def localCtor : ObjectId := 3
def foreignCtor : ObjectId := 7
def targetId : ObjectId := 10
def getterId : ObjectId := 13
def bufferId : ObjectId := 14
def sourceId : ObjectId := 15
def exceptionCtor : ObjectId := 16
def objectCtor : ObjectId := 1

def Target.location : Target → Realm
  | .remote => remoteRealm
  | _ => localRealm

def Proto.id : Proto → ObjectId
  | .custom => 12
  | .current => 4
  | .remote => 8

def intrinsic (r : Realm) := if r.objectPrototype = remoteRealm.objectPrototype
  then Proto.remote.id else Proto.current.id

def fn (owner : Realm) : Object := { prototype := some owner.functionPrototype }
def constructor (owner : Realm) (i : ObjectId) :=
  (fn owner).put protoKey (.data (.object i) false false false)
def proto (parent : Option ObjectId) (f : ObjectId) :=
  ({prototype := parent} : Object).put (key "constructor") (.data (.object f) true false true)

def Target.initial (t : Target) :=
  if t = .accessor then fn t.location
  else (fn t.location).put protoKey (.data (.object 11) true false false)

def Target.replacement : Target → V
  | .custom => .object Proto.custom.id
  | _ => .primitive .null

def Target.final (t : Target) :=
  if t = .accessor then (fn t.location).put protoKey (.accessor (some getterId) none false false)
  else (fn t.location).put protoKey (.data t.replacement true false false)

def shape (t : Target) (target : Object) : World :=
  ⟨[proto none objectCtor,constructor localRealm 0,{prototype := some 0},
    constructor localRealm Proto.current.id,proto (some 18) localCtor,
    {},{prototype := some 5},constructor remoteRealm Proto.remote.id,proto (some 19) foreignCtor,
    fn remoteRealm,target,proto (some t.location.objectPrototype) targetId,
    {prototype := some 0},fn localRealm,{},{},constructor localRealm 17,
    proto (some 0) exceptionCtor,{prototype := some 0},{prototype := some 5}],()⟩

def Target.before (t : Target) := shape t t.initial
def Target.world (t : Target) := shape t t.final

def error (h : World) := h.allocate {prototype := some 17}

def calls : Calls Unit := fun id self args h =>
  match id,self,args with
  | 13,.object 10,[] =>
    let (i,u) := error h
    (.throwValue (.object i),u)
  | _,_,_ => (.typeError,h)

def Target.ops (t : Target) : ConstructorRealm.Ops Unit :=
  ⟨calls,fun i => if i = targetId then some t.location else none,1⟩

def Target.Setup (t : Target) : Prop :=
  match t with
  | .accessor =>
    t.before.node targetId = some t.initial ∧ t.initial.own protoKey = none ∧
    Properties.Applied t.initial protoKey {getter := some (some getterId)} t.final ∧
    t.before.setNode targetId t.final = t.world
  | _ => Objects.Set calls t.before targetId protoKey t.replacement (.object targetId) 1
      (.normal true,t.world)

theorem Target.setup (t : Target) : t.Setup := by
  cases t with
  | accessor => exact ⟨rfl,rfl,Properties.define_iff.mp rfl,rfl⟩
  | custom | current | remote => exact set_iff.mpr rfl

structure RealmReady (e : Element) : Prop where
  bound : TypedArrayIndexRealm.Bound e
  descriptor : TypedArrayFamily.own e .constructor (.named "prototype") = some
    (.data (.object (TypedArrayFamily.address .prototype e)) false false false)
  back : TypedArrayFamily.own e .prototype (.named "constructor") = some
    (.data (.object (TypedArrayFamily.address .constructor e)) true false true)
  ordinary : TypedArrayFamily.address .constructor e ≠ TypedArrayFamily.address .prototype e
  distinct : Proto.current.id ≠ Proto.remote.id ∧ localCtor ≠ foreignCtor
  current : ∀ t : Target, Get calls t.world localCtor protoKey (.object localCtor) 1
    (.normal (.object Proto.current.id),t.world)
  other : Get calls Target.remote.world foreignCtor protoKey (.object foreignCtor) 1
    (.normal (.object Proto.remote.id),Target.remote.world)
  realm : Target.remote.ops.realm targetId = some remoteRealm ∧ intrinsic remoteRealm = Proto.remote.id

theorem ready (e : Element) : RealmReady e :=
  ⟨TypedArrayIndexRealm.bound e,rfl,rfl,
   (fun h => by cases (TypedArrayFamily.address_unique h).1),
   ⟨by decide,by decide⟩,fun _ => get_iff.mpr rfl,get_iff.mpr rfl,⟨rfl,rfl⟩⟩

def Target.chosen : Target → Option Proto
  | .accessor => none
  | .custom => some .custom
  | .current => some .current
  | .remote => some .remote

theorem Target.selected {t : Target} {p : Proto} (yes : t.chosen = some p) :
    ConstructorRealm.Read t.ops targetId intrinsic t.world (.normal p.id,t.world) := by
  cases t with
  | accessor => cases yes
  | custom => cases yes;exact .normal (get_iff.mpr rfl) .object
  | current =>
    cases yes
    exact .normal (get_iff.mpr rfl) (.other (v := .primitive .null)
      (fun _ h => by cases h) (r := localRealm) rfl)
  | remote =>
    cases yes
    exact .normal (get_iff.mpr rfl) (.other (v := .primitive .null)
      (fun _ h => by cases h) (r := remoteRealm) rfl)

def raised : Outcome Unit V :=
  let (i,u) := error Target.accessor.world
  (.throwValue (.object i),u)

theorem failure :
    Get calls Target.accessor.world targetId protoKey (.object targetId) 1 raised ∧
    (error Target.accessor.world).2.node (error Target.accessor.world).1 =
      some {prototype := some 17} ∧
    Get calls raised.2 (error Target.accessor.world).1 (key "constructor")
      (.object (error Target.accessor.world).1) 2 (.normal (.object exceptionCtor),raised.2) :=
  ⟨get_iff.mpr rfl,Heap.node_allocate _ _,get_iff.mpr rfl⟩
end JsProof.Test262.TypedCtorProto
