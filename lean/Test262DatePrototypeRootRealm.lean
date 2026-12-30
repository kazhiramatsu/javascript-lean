import ObjectPrototypeSelf
import Test262DatePeerCopyRealm

/-! Ordinary realm projection. The legacy __proto__ accessor is
inherited, so its receiver is Date.prototype rather than its holder.
The built-in @@hasInstance is inherited from Function.prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DatePrototypeRoot
open Objects
open DatePeerCopy (ctor original descriptor fn)
open GeneratorMeta (key V)

def functionPrototype : Object := {prototype:=some 3, properties:=[(.symbol 1,.data (.object 10) false false false)]}
def objectPrototype : Object := {properties:=[
  (Prototypes.legacyKey,.accessor (some 11) (some 12) false true)]}
def global : Object := {prototype:=some 3,properties:=[
  (key "Date",descriptor (.object 0)),(key "Object",descriptor (.object 9))]}
def objectConstructor : Object := {prototype:=some 2,properties:=[
  (key "prototype",.data (.object 3) false false false)]}

def initial : Heap Unit :=
  ⟨[ctor .home,original .home,functionPrototype,objectPrototype,
    fn .home,fn .home,fn .home,fn .home,global,objectConstructor,
    fn .home,fn .home,fn .home],()⟩

def call : Objects.Calls Unit
  | 11,.object i,[],h => (Lineage.direct h i).getD (.typeError,h)
  | _,_,_,h => (.typeError,h)

def ops : HasInstance.Ops Unit where
  callable _ i := decide (i = 0)
  target _ _ := none
  delegate _ _ _ := none
  prototype h i := Objects.get call h i (key "prototype") (.object i) 1
  walk := HasInstance.ordinaryWalk

def load (i : ObjectId) (k : Key) (j : ObjectId) (fuel := 1) :=
  Get call initial i k (.object i) fuel (.normal (.object j),initial)

structure Resolved : Prop where
  date : load 8 (key "Date") 0
  proto : load 0 (key "prototype") 1
  inheritedFn : load 0 (.symbol 1) 10 2
  ordinary : HasInstance.Ordinary ops initial 0 1
  object : load 8 (key "Object") 9
  parent : load 9 (key "prototype") 3

theorem resolved : Resolved :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,⟨rfl,rfl,rfl,rfl⟩,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem membership : HasInstance.ResultOf ops initial (.object 0) (.object 1)
    (.normal false,initial) ∧ ¬ Reach initial 1 1 := by
  have hit : Lineage.contains initial 1 1 = some false := rfl
  exact ⟨HasInstance.run_iff.mp ((HasInstance.self_iff resolved.ordinary).mpr hit),
    fun reach => Bool.noConfusion ((Lineage.contains_iff hit).mpr reach)⟩

theorem inherited : load 1 Prototypes.legacyKey 3 2 ∧
    Lineage.direct initial 1 = some (.normal (.object 3),initial) ∧
    Lineage.direct initial 3 = some (.normal (.primitive .null),initial) :=
  ⟨get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.DatePrototypeRoot
