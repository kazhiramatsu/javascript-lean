import Test262TypedCtorPopArray
import Test262ArrayIteratorStart

/-!
A fresh array iterator and every subsequent array iterator share
the observed %ArrayIteratorPrototype%. Install the replacement using
ordinary Set and retain the writable, non-enumerable configuration.
Past callback arrays are unreachable when values is reassigned.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedCtorObject (State Memory Event emit answer unsupported small)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open IteratorPlan (staticRead static_get)

open Keyed.Constructor (nextKey)

def emptyId := TypedStaticGate.Id.getter
def probe := TypedStaticGate.Id.lengthObject
def holder := TypedStaticGate.Id.record
def replacement := TypedStaticGate.Id.method
def link (n : ObjectId) := Descriptor.data (.object n) true false true
def iteratorObj : Object := {prototype:=some holder}
def holderObj (f : ObjectId) := ordinary.put nextKey (link f)
def arrayObj (xs : List Nat) :=
  Arrays.build (some arrayProto) xs.length (xs.map fun x => some (number x))
def proto : Object :=
  let raw := Arrays.build (some root) 0 []
  ((raw.put iteratorKey (link openIt)).put
    (key "values") (link openIt)).put (key "pop") (link popFn)

def before (p : Program) : Memory :=
  let h := TypedCtorObject.base (arrayObj [p.arg]) {}
  let h := (h.setNode arrayProto proto).setNode values (arrayObj p.values)
  let h := (h.setNode emptyId (arrayObj [])).setNode probe iteratorObj
  (h.setNode iter iteratorObj).setNode holder (holderObj next)

def initial (p : Program) : Memory :=
  (before p).setNode holder (holderObj replacement)

structure Installed (p : Program) : Prop where
  creation : ArrayIterator.Created .bare
  empty : ∀ call, Get call (before p) emptyId (key "values") (.object emptyId) 2
    (.normal (.object openIt),before p)
  parent : ∀ r, Lineage.objectGet r (before p) (.object probe) =
    some (.normal (.object holder),before p)
  installed : ∀ call, Objects.Set call (before p) holder nextKey (.object replacement)
    (.object holder) 1 (.normal true,initial p)
  method : ∀ call, Get call (initial p) src iteratorKey (.object src) 2
    (.normal (.object openIt),initial p)
  inherited : ∀ call, Get call (initial p) iter nextKey (.object iter) 2
    (.normal (.object replacement),initial p)
  array : Arrays.literal (some arrayProto) (p.values.map fun x => some (number x)) =
    some (arrayObj p.values)

theorem installed (p : Program) (small : p.values.length ≤ 5) : Installed p := by
  refine ⟨ArrayIterator.created _,fun _ => get_iff.mpr rfl,?_,fun _ => set_iff.mpr rfl,
    fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl,?_⟩
  · intro r
    rw [Lineage.object_agrees]
    exact rfl
  · rw [Arrays.literal,List.length_map,ite_eq_left (Nat.le_trans small (by decide))]
    rfl
end JsProof.Test262.TypedCtorPop
