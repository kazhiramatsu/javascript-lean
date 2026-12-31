import Test262TemporalShiftErrorRealm

/-!
Give a concrete nonempty realm for every accepted receiver family. The constructor, the two methods, RangeError, Number and Duration all have separate identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

def exampleEnv : Env :=
  ⟨⟨⟨0,1,2,3,fun f => if f = .duration then 9 else 4,5,
    fun i => i == 3 || i == 5 || i == 7 || i == 8 || i == 10 || i == 12⟩,6,7⟩,10,8,11⟩

def namespaceObject (f : Family) :=
  (box "Duration" 8).put (key f.name) (.data (.object 3) true false true)

def methods := (box "add" 5).put (key "subtract") (.data (.object 10) true false true)
def numbers := ({} : Object).put safeKey (.data safeValue false false false)

def world (f : Family) : World Unit :=
  ⟨⟨[namespaceObject f,{}, {},owner 4,methods,{},box "constructor" 7,{},owner 9,box "negated" 12,{},numbers,{}],
    ()⟩,fun _ => none,0⟩

theorem possible (ok : admitted f = true) : Context exampleEnv f (world f) := by
  have names : key "Duration" ≠ key f.name := by
    cases f <;> first | decide | cases ok
  have proto : exampleEnv.base.prototype f = 4 := by
    cases f <;> first | rfl | cases ok
  refine ⟨?_,by decide,⟨namespaceObject f,rfl,?_⟩,
    ⟨owner 9,rfl,Object.own_put _ _ _⟩,⟨rfl,rfl⟩,⟨numbers,rfl,Object.own_put _ _ _⟩⟩
  · intro sub
    refine ⟨⟨namespaceObject f,rfl,Object.own_put _ _ _⟩,?_,?_,?_,
      ⟨box "constructor" 7,rfl,Object.own_put _ _ _⟩⟩
    · change TemporalBuiltin.PrototypeSlot _ 3 (exampleEnv.base.prototype f)
      rw [proto]
      exact ⟨owner 4,rfl,Object.own_put _ _ _⟩
    · have same : TemporalInvalid.holder (exampleEnv.here sub) (site f sub) = 4 := by
        cases sub <;> exact proto
      rw [same]
      refine ⟨methods,rfl,?_⟩
      cases sub with
      | false =>
        have ne : key "add" ≠ key "subtract" := by decide
        exact (Object.own_put_other _ ne _).trans (Object.own_put _ _ _)
      | true => exact Object.own_put _ _ _
    · cases sub <;> rfl
  · exact (Object.own_put_other _ names _).trans (Object.own_put _ _ _)

end JsProof.Test262.TemporalShiftError
