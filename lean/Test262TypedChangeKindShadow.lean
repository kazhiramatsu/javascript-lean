import Test262TypedChange
import Test262TypedSpeciesEdit
import ObjectLineage

/-!
The ordinary-property projection uses local slots 0,1,2 for the
view, its concrete prototype and the constructor. Slot 3 points to a
fresh species holder and slot 12 to the other constructor. Prove that
a hypothetical constructor read really would see each edit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedChange (Row Action Origin Invoked)
open TypedSpecies (initial State Memory Edit Changed symbol customId resultId call)
open SpeciesConstructor (ctorKey)
open TypedArrayFamily (address)
open TypedArrayInstances (created PrototypeRead)
open TypedArrays.Species (Created)
open TypedSameType (intrinsic allocate)
inductive Override where
  | other | holder | poison
  deriving Repr, Lean.ToExpr, DecidableEq

def different (e : Element) : Element := if e = .uint8 then .int32 else .uint8

theorem distinct (e : Element) :
    different e ≠ e ∧ intrinsic (different e) ≠ intrinsic e ∧
    address .prototype (different e) ≠ address .prototype e := by
  have ne : different e ≠ e := by cases e <;> decide
  exact ⟨ne,fun h => ne (TypedArrayFamily.address_unique h).2,
    fun h => ne (TypedArrayFamily.address_unique h).2⟩

def speciesBox : Object :=
  {properties := [(symbol,.data (.object customId) true true true)]}

def Override.before : Override → Memory
  | .holder => initial.setNode 3 speciesBox
  | _ => initial

def Override.change : Override → Edit
  | .other => .write .own (.object customId)
  | .holder => .write .own (.object 3)
  | .poison => .getter .own true

def Override.own : Override → Descriptor
  | .other => .data (.object customId) true true true
  | .holder => .data (.object 3) true true true
  | .poison => .accessor (some 5) none false false

def Override.after (o : Override) : Memory :=
  o.before.setNode 0 {prototype:=some 1,properties:=[(ctorKey,o.own)]}

def Exposes (h : Memory) : Override → Prop
  | .other => Get call h 0 ctorKey (.object 0) 4 (.normal (.object customId),h)
  | .holder => Properties.Applied {} symbol
      (.full (.data (.object customId) true true true)) speciesBox ∧
    Get call h 0 ctorKey (.object 0) 4 (.normal (.object 3),h) ∧
    Get call h 3 symbol (.object 3) 4 (.normal (.object customId),h)
  | .poison => Get call h 0 ctorKey (.object 0) 4
      (.throwValue TypedSpecies.error,{h with extra:={calls:=[⟨5,.object 0,[]⟩]}})

structure Edited (o : Override) : Prop where
  ordinary : TypedArrayIndex.Classified ctorKey .ordinary
  assignment : Changed o.before o.change o.after
  silent : o.after.extra.calls = []
  observable : Exposes o.after o

theorem edited (o : Override) : Edited o := by
  refine ⟨TypedSpecies.ordinary.1,TypedSpecies.changed ?_,?_,?_⟩
  · cases o <;> rfl
  · cases o <;> rfl
  · cases o with
    | other => exact Objects.get_iff.mpr rfl
    | holder => exact ⟨Properties.define_iff.mp rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl⟩
    | poison => exact Objects.get_iff.mpr rfl

-- The result's local slot 10 and prototype slot 1 in the key projection
-- correspond to an allocation of e with the concrete intrinsic prototype.
structure SamePrototype (e : Element) (h : Memory) (n : Nat) : Prop where
  read : PrototypeRead e (address .prototype e)
  creation : TypedArrayInstances.Created e n TypedArrayInstances.initial
  intrinsicCall : Created (allocate e n) e (.size n) (intrinsic e) h (.normal (fresh e n),h)
  parent : (created e).prototype = some (address .prototype e)
  observed : ∀ r : Boxing.Realm State,
    Lineage.objectGet r h (.object resultId) = some (.normal (.object 1),h)
  excludes : (created e).prototype ≠ some (address .prototype (different e))

theorem samePrototype (e : Element) (o : Override) (n : Nat) :
    SamePrototype e o.after n := by
  exact ⟨TypedArrayInstances.prototype_read e,
    TypedArrayInstances.allocate e n (Nat.le_of_eq TypedArrayInstances.initial_next.symm),
    (TypedSameType.allocated e n).construct o.after,rfl,
    fun _ => by cases o <;> rfl,fun eq => (distinct e).1
      (TypedArrayInstances.unique_parent eq).symm⟩
end JsProof.Test262.TypedChangeKind
