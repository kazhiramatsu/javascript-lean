import Test262TypedSliceCastRead
import Test262TypedArrayInstance

/-!
Two projections of the selected built-in constructor. In the species
heap, object 3 is the empty ordinary constructor holder, 12 denotes the
replacement intrinsic, and 16 is its distinct typed array prototype.
Check the same prototype and constructor reads on the concrete family
projection using the address selected by the conditional expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSpecies (Memory Changed selection call)
open SpeciesConstructor (Selected ctorKey)
open TypedArrayFamily (projection holder_node own_key)

def protoId := 16

def initial : Memory :=
  let h := TypedSpecies.initial.setNode customId
    {properties:=[(key "prototype",.data (.object protoId) false false false)]}
  let t := h.setNode protoId {properties:=[(ctorKey,.data (.object customId) true false true)]}
  t.setNode resultId {}

def holder := (TypedSpecies.applyEdit initial (.write .own (.object 3))).getD initial
def stored := (TypedSpecies.applyEdit holder (.write .species (.object customId))).getD holder

def allocate (h : Memory) := h.setNode resultId {prototype:=some protoId}
def returned := allocate stored

def ReadsObject (h : Memory) (id : Nat) (prop : Key) (v : Nat) :=
  Get call h id prop (.object id) 4 (.normal (.object v),h)

structure Installed : Prop where
  assigned : Changed initial (.write .own (.object 3)) holder
  assignedSpecies : Changed holder (.write .species (.object customId)) stored
  selected : Selected selection stored 0 (.normal customId,stored)
  prototype : ReadsObject stored customId (key "prototype") protoId
  constructorRead : ReadsObject returned resultId ctorKey customId
  different : customId ≠ 2

theorem installed : Installed :=
  ⟨TypedSpecies.changed rfl,TypedSpecies.changed rfl,SpeciesConstructor.run_iff.mp rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,by decide⟩

def Lookup (kind : Element) :=
  let h := projection kind .prototype (.named "constructor")
  ∀ call : Calls Unit, Get call h (address .prototype kind) ctorKey
    (.object resultId) 1 (.normal (.object (address .constructor kind)),h)

theorem lookup (kind : Element) : Lookup kind := by
  intro call
  change Get call (projection kind .prototype (.named "constructor")) (address .prototype kind)
    (TypedArrayProperties.propertyKey (.named "constructor")) _ _ _
  refine ⟨_,.own (holder_node _ _ _) ?_,.data (w:=true) (e:=false) (c:=true)⟩
  rw [own_key]
  rfl

structure Native (k : Element) (n : Nat) : Prop where
  real : TypedArrayInstances.Created k n TypedArrayInstances.initial
  read : Lookup k
  localProto : ReadsObject stored customId (key "prototype") protoId
  localCtor : ReadsObject returned resultId ctorKey customId

theorem native (k : Element) (n : Nat) : Native k n :=
  ⟨TypedArrayInstances.allocate k n (Nat.le_refl _),lookup k,installed.prototype,
    installed.constructorRead⟩
end JsProof.Test262.TypedSliceCast
