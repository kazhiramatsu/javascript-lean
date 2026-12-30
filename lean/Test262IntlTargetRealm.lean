import Test262IntlTargetSyntax
import Test262IntlConstructionFacts
import ObjectDynamicFunction
import ObjectArrayCreate
import ObjectIteratorIndexedData

/-!
A fresh ordinary Function with empty parameter list and body. Keep the current realm and foreign realm intrinsic addresses disjoint. Unreachable foreign slots are inert when no realm is requested. The target function's writable, non-configurable prototype property is independent of the service constructor's slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service)
open GeneratorMeta (fn hidden link)
open IntlConstruction (arity initial ctor proto objectProto functionProto functionCtor
  global root calls localRealm tag)

def otherObject : ObjectId := 11
def otherFunction : ObjectId := 12
def otherGlobal : ObjectId := 13
def otherRoot : ObjectId := 14
def otherCtor : ObjectId := 15
def otherProto : ObjectId := 16
def otherFunctionCtor : ObjectId := 17
def arrayProto : ObjectId := 18
def target : ObjectId := 19
def defaultObject : ObjectId := 20

def foreignRealm : ConstructorRealm.Realm := ⟨otherObject,otherFunction⟩
def home (foreign : Bool) := if foreign then foreignRealm else localRealm
def choose (r : ConstructorRealm.Realm) := if r.objectPrototype = otherObject then otherProto else proto
def operations (foreign : Bool) : ConstructorRealm.Ops Unit :=
  ⟨calls,fun i => if i = target then some (home foreign) else none,1⟩

def foreignNodes (s : Service) : List Object :=
  let plain : Object := {prototype:=some otherObject}
  [{},plain,
   {plain with properties:=[hidden "Intl" (.object otherRoot) true,
    hidden "Function" (.object otherFunctionCtor) true]},
   {plain with properties:=[hidden s.name (.object otherCtor) true]},
   fn otherFunction s.name (arity s) [link otherProto false],
   {plain with properties:=[hidden "constructor" (.object otherCtor) true,
     (IntlConstruction.tagKey,tag (some s.name))]},
   fn otherFunction "Function" 1 [link otherFunction false]]

def actor (foreign : Bool) :=
  fn (home foreign).functionPrototype "anonymous" 0 [link defaultObject true]

def start (foreign : Bool) (s : Service) : Store :=
  let r := home foreign
  let others := if foreign then foreignNodes s else List.replicate 7 ({} : Object)
  let array := Arrays.build (some objectProto) 0 []
  let initialPrototype : Object :=
    {prototype:=some r.objectPrototype,properties:=[hidden "constructor" (.object target) true]}
  ⟨(initial s).nodes ++ others ++ [array,actor foreign,initialPrototype],()⟩

def rootId (foreign : Bool) := if foreign then otherRoot else root
def ctorId (foreign : Bool) := if foreign then otherCtor else ctor
def globalId (foreign : Bool) := if foreign then otherGlobal else global

def Has (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  ∀ call, Get call h i k (.object i) h.nodes.length (.normal v,h)

open Objects.Iteration

def resolves (h : Store) (i : ObjectId) (k : Key) (v : V) :=
  decide (Indexed.read h i k = some v)

theorem resolved {h i k v} (ok : resolves h i k v = true) : Has h i k v :=
  Indexed.get_data (of_decide_eq_true ok)

def linked (foreign : Bool) (s : Service) (h : Store) :=
  resolves h (globalId foreign) (key "Intl") (.object (rootId foreign)) &&
  resolves h (rootId foreign) (key s.name) (.object (ctorId foreign)) &&
  resolves h (ctorId foreign) (key "prototype") (.object (choose (home foreign)))

structure Linked (foreign : Bool) (s : Service) (h : Store) : Prop where
  namespaceRead : Has h (globalId foreign) (key "Intl") (.object (rootId foreign))
  constructorRead : Has h (rootId foreign) (key s.name) (.object (ctorId foreign))
  prototypeRead : Has h (ctorId foreign) (key "prototype") (.object (choose (home foreign)))

theorem linked_ok {foreign s h} (ok : linked foreign s h = true) : Linked foreign s h := by
  rw [linked,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨resolved ok.1.1,resolved ok.1.2,resolved ok.2⟩

structure Installed (foreign : Bool) (s : Service) : Prop where
  emptySource : DynamicFunction.separate [] = ⟨[],[]⟩
  path : Has (start foreign s) (globalId foreign) (key "Function")
    (.object (if foreign then otherFunctionCtor else functionCtor))
  targetNode : (start foreign s).node target = some (actor foreign)
  field : (actor foreign).own ConstructorRealm.protoKey =
    some (.data (.object defaultObject) true false false)
  realm : (operations foreign).realm target = some (home foreign)
  distinct : choose foreignRealm ≠ choose localRealm

theorem installed (foreign : Bool) (s : Service) : Installed foreign s := by
  refine ⟨DynamicFunction.zero_arguments,?_,?_,?_,rfl,by decide⟩
  · apply Indexed.get_data
    cases foreign <;> rfl
  · cases foreign <;> rfl
  · rfl

end JsProof.Test262.IntlTarget
