import Test262TypedWindowAliasUpdate
import Test262TypedTransformSpecies

/-!
Ordinary properties are independent from the byte store. The shared
projection adds the native constructor's prototype, then (for the foo
scripts only) observes the source's ordinary [[Set]] prior to selection.
Species selection and native construction use that updated heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot Filled region)
open TypedSetCopy (Contents)
open TypedArrays.Window (Method Request Span Bound)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedWindow (output op rebase post)
open TypedArraySetup (factories tracks)
open TypedArrays.Species (Produced Sufficient)
open TypedTransform.Projection (start middle foo first plain ordinary)
open TypedSpecies (Memory call)
open SpeciesConstructor (Selected ctorKey)

def before (added : Bool) := if added then middle else start
def after (added : Bool) := (call 15 (.object 2) [] (before added)).2

structure Metadata (added : Bool) : Prop where
  set : added = true → TypedArrayIndex.Classified foo .ordinary ∧
    Objects.Set call start 0 foo (num 42) (.object 0) 4 (.normal true,before added)
  selectionOK : Selected selection (before added) 0 (.normal 2,after added)
  events : (after added).extra.calls = [⟨15,.object 2,[]⟩]
  src : Get call (after added) 0 ctorKey (.object 0) 4 (.normal (.object 2),after added)
  dst : Get call (after added) resultId ctorKey (.object resultId) 4
    (.normal (.object 2),after added)
  instanceOf : HasInstance.ResultOf ordinary (after added) (.object 2) (.object resultId)
    (.normal true,after added)
  prototype : ∀ r, Lineage.objectGet r (after added) (.object resultId) =
      some (.normal (.object 1),after added) ∧
    Lineage.objectGet r (after added) (.object 0) = some (.normal (.object 1),after added)
  retained : added = true → (after added).node 0 = some first
  empty : (after added).node resultId = some plain

theorem metadata (added : Bool) : Metadata added := by
  cases added
  · have exactKind := TypedTransform.Projection.same_kind false
    exact ⟨(fun bad => by cases bad),exactKind.selected,exactKind.events,exactKind.src,
      exactKind.dest,exactKind.instanceOf,exactKind.parent,(fun bad => by cases bad),exactKind.own.1⟩
  have edited := TypedTransform.Projection.added
  exact ⟨fun _ => ⟨edited.1,edited.2.2.1⟩,SpeciesConstructor.run_iff.mp rfl,rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,HasInstance.run_iff.mp rfl,
    fun _ => ⟨rfl,rfl⟩,fun _ => rfl,rfl⟩

def Created (w : Witness) (cut : Span) (m : Method) (added : Bool) : Prop :=
  let args := cut.arguments w.view m
  let dst := output w cut m
  TypedWindow.Native w args dst ∧ dst.id ≠ w.id ∧
    Produced (TypedSpeciesDefault.returned 2 args dst id) w args
      (before added) (.normal dst,after added)

theorem created {a : Input} {e : Element} {f : Factory} {cut : Span}
    {m : Method} (ok : TypedWindow.Constructed (original a e f) cut m) (added : Bool) :
    Created (original a e f) cut m added :=
  ⟨ok.native,ok.different,TypedSpeciesDefault.produced
    (src:=original a e f) (metadata added).selectionOK
    (TypedArrays.Species.produced ok.created).1 id⟩

def Own (w : Witness) (le : Bool) (mem : Bytes) (d : Option Descriptor) :=
  TypedArrayIndex.inspect ⟨w,le,mem⟩ (after true) foo = some d

theorem absent (a : Input) (e : Element) (f : Factory) (le : Bool) (mem : Bytes)
    (m : Method) (cut : Span) :
    Own (original a e f) le mem (some (.fresh (num 42))) ∧
    Own (output (original a e f) cut m) le mem none := by
  have choices := metadata true
  have ordinary := (choices.set rfl).1
  refine ⟨TypedArrayIndex.own_iff.mpr (.ordinary (o:=first) ordinary (choices.retained rfl)),?_⟩
  cases m <;>
    exact TypedArrayIndex.own_iff.mpr (.ordinary (o:=plain) ordinary choices.empty)
end JsProof.Test262.TypedWindowAlias
