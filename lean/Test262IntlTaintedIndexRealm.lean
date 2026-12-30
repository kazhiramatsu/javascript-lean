import Test262IntlTaintedIndexRead
import Test262IntlConstructionFacts
import ObjectDefineOwn

/-!
Install the actual testIntl.js accessor using the ordinary descriptor
rules. It is an inherited throwing setter, not an inert marker. A Set
on an instance would enter it, as demonstrated by the negative control.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTaintedIndex
open Values Objects


open Intl (Service)
open IntlConstruction (objectProto functionProto global objectCtor initial read access
  proto ctor bound Selected selected reads)
open GeneratorMeta (Store key fn)
open Assign (indexKey)
open ConstructorRealm (instanceObject)

def home : Object := {properties:=[(key "toString",.data (.object 9) true false true)]}
def setterId := 11
def errorProto := 12
def arrayProto := 13
def freshId := 14
def fields : Properties.Fields :=
  {setter:=some (some setterId),enumerable:=some false,configurable:=some true}
def setter : Descriptor := .accessor none (some setterId) false true
def changed := home.put (indexKey 1) setter
def before (s : Service) : Store :=
  let h := ((initial s).allocate (fn functionProto "set" 1)).2
  let t := (h.allocate {prototype:=some objectProto}).2
  (t.allocate (Arrays.build (some objectProto) 0 [])).2
def after (s : Service) := (before s).setNode objectProto changed
def made (s : Service) := ((after s).allocate (instanceObject proto)).2

def poison : Calls Unit := fun fn _ _ h =>
  if fn = setterId then (.throwValue (.object h.nodes.length),
    (h.allocate {prototype:=some errorProto}).2) else (.typeError,h)

def context (s : Service) : ConstructorRealm.Ops Unit :=
  ⟨poison,fun i => if i = ctor then some IntlConstruction.localRealm else none,
    (after s).nodes.length⟩

structure Installed (s : Service) : Prop where
  ctorRead : access (before s) global (key "Object") (.object objectCtor)
  protoRead : access (before s) objectCtor (key "prototype") (.object objectProto)
  initial : (before s).node objectProto = some home
  define : Properties.Applied home (indexKey 1) fields changed
  node : (after s).node objectProto = some changed
  own : changed.own (indexKey 1) = some setter
  abrupt : ∀ v, Objects.set poison (made s) freshId (indexKey 1) v (.object freshId) 3 =
    some (.throwValue (.object (made s).nodes.length),
      ((made s).allocate {prototype:=some errorProto}).2)

theorem installed (s : Service) : Installed s :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,rfl,Properties.define_iff.mp rfl,rfl,rfl,fun _ => rfl⟩

theorem selectedCtor (s : Service) : Selected s (after s) :=
  ⟨IntlConstruction.registered s,get_iff.mpr rfl,get_iff.mpr (by cases s <;> rfl),get_iff.mpr rfl⟩

theorem allocated (s : Service) :
    Intl.instanceAt (context s) (fun _ => proto) ctor (after s) = some (.normal freshId,made s) := rfl

end JsProof.Test262.IntlTaintedIndex
