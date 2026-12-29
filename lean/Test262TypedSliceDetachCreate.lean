import Test262TypedSliceDetachConstruct

/-!
Separate outcomes of TypedArraySpeciesCreate. A normal Construct can be
followed by a failed ValidateTypedArray on its detached result. Otherwise
the fresh result has the exact requested size and matching content type.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)
open TypedArrays (validate witness)
open TypedArrays.Species (big finish)
variable {a : Task} {e : Element} {f : Factory}

def Content (a : Task) (e : Element) := big (a.hook.kind e) = big e

theorem source_gone (good : a.hook ≠ .result) (e : Element) (f : Factory) :
    (TypedArrays.Window.reload ((ops a e f).load (finalHeap a e)) (sample a e f)).outOfBounds =
      true := by
  have own : a.hook.owner = sourceBuffer := by
    cases h : a.hook with
    | result => exact (good h).elim
    | _ => rfl
  have erased := (capacities a e f).2.1
  rw [own] at erased
  change (Witness.mk 0 (sample a e f).view
    ((ops a e f).load (finalHeap a e) sourceBuffer)).outOfBounds = _
  rw [erased]; rfl

def validation (a : Task) (e : Element) (f : Factory) :=
  validate ((ops a e f).slots (finalHeap a e)) ((ops a e f).load (finalHeap a e))
    (.object resultId)

theorem valid (good : a.hook ≠ .result) (e : Element) (f : Factory) :
    validation a e f = .normal (result a e f) := by
  have live := (capacities a e f).2.2.1 good
  have enough : (result a e f).outOfBounds = false := by
    cases status : (result a e f).outOfBounds with
    | false => rfl
    | true =>
      have length := result_size a e f
      rw [(TypedArrays.out_of_bounds status).1] at length
      cases length
  rw [validation,TypedArrays.read_present (returned a e f)]
  have ready : witness ((ops a e f).load (finalHeap a e)) resultId
      (result a e f).view = result a e f := by
    change Witness.mk resultId _ ((ops a e f).load (finalHeap a e) outputBuffer) = _
    rw [live]
    rfl
  rw [ready,enough]
  rfl

theorem invalid (bad : a.hook = .result) (e : Element) (f : Factory) :
    validation a e f = .typeError := by
  rw [validation,TypedArrays.read_present (returned a e f)]
  have gone := (capacities a e f).2.1
  rw [bad] at gone
  have off : (witness ((ops a e f).load (finalHeap a e)) resultId
      (result a e f).view).outOfBounds = true := by
    change (Witness.mk resultId _ ((ops a e f).load (finalHeap a e) outputBuffer)).outOfBounds = _
    rw [show (ops a e f).load (finalHeap a e) outputBuffer = .detached from gone]
    rfl
  rw [off]
  rfl

def Stage (a : Task) (e : Element) (f : Factory) (ans : Objects.Completion Witness) :=
  Produced (ops a e f) (sample a e f) (args a) (entry a) (ans,finalHeap a e)

theorem created (good : a.hook ≠ .result) (ok : Content a e) (f : Factory) :
    Stage a e f (.normal (result a e f)) := by
  refine .normal (choice a) (.normal (a:=.object resultId)
    (t:=finalHeap a e) (called a e f) ?_)
  exact Prod.ext ((TypedArrays.Species.validated (ops:=ops a e f) (h:=finalHeap a e) (k:=e)
    (args:=args a) (v:=.object resultId)).mpr
    ⟨valid good e f,⟨⟨_,result_size _ _ _,Nat.le_refl _⟩,ok⟩⟩) rfl

theorem failed (bad : a.hook = .result) (e : Element) (f : Factory) :
    Stage a e f .typeError := by
  refine .normal (choice a) (.normal (a:=.object resultId)
    (t:=finalHeap a e) (called a e f) (Prod.ext ?_ rfl))
  change TypedArrays.Species.finish (ops a e f) _ _ (.object resultId) (finalHeap a e) = _
  have off := invalid bad e f
  unfold validation at off
  rw [TypedArrays.Species.finish,off]
end JsProof.Test262.TypedSliceDetach
