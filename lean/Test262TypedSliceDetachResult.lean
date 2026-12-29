import Test262TypedSliceDetachCreate
import Test262TypedArraySubarray

/-!
The post-call split follows the actual completion. A destination that
fails validation cannot reach source revalidation. For count zero, the
returned value is the constructed destination itself. Its constructor
and buffer are read independently of the source's current byte length.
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
open TypedArrays.Window (Invoked reload)
open TypedArrayStates (Layout target bufferId)
open TypedArrayBrands (enter)
variable {a : Task} {e : Element} {f : Factory}

def Responds (a : Task) (e : Element) (f : Factory) (ans : Objects.Completion Transfer) :=
  Invoked (ops a e f) (sample a e f) a.run.span (entry a) (ans,finalHeap a e)

theorem bad_result (bad : a.hook = .result) (e : Element) (f : Factory) :
    Stage a e f .typeError ∧ validation a e f = .typeError ∧ Responds a e f .typeError :=
  ⟨failed bad e f,invalid bad e f,.typeError (failed bad e f)⟩

theorem bad_source (live : a.hook ≠ .result) (ok : Content a e) (f : Factory)
    (pos : 0 < a.run.span.count) :
    Stage a e f (.normal (result a e f)) ∧
    validation a e f = .normal (result a e f) ∧ Responds a e f .typeError :=
  ⟨created live ok f,valid live e f,
    .normal (created live ok f) ⟨.invalid pos (source_gone live e f),rfl⟩⟩

structure Observed (a : Task) (e : Element) (f : Factory) : Prop where
  destination : Stage a e f (.normal (result a e f))
  off : (reload ((ops a e f).load (finalHeap a e)) (sample a e f)).outOfBounds = true
  returned : Responds a e f (.normal (.empty (result a e f)))
  length : (result a e f).length = some 0
  originalBuffer :
    enter ((a.run.source.layout e f).store .detached) target [] .buffer =
      some (.returned (.object bufferId))
  newBuffer :
    enter ((a.target.layout (a.hook.kind e) f).store (result a e f).capacity) target [] .buffer =
      some (.returned (.object bufferId))
  distinct : (result a e f).view.buffer ≠ (sample a e f).view.buffer
  ctor : TypedArrayDetach.Original (a.target.layout (a.hook.kind e) f)

theorem skipped (live : a.hook ≠ .result) (ok : Content a e) (f : Factory)
    (empty : a.run.span.count = 0) : Observed a e f :=
  ⟨created live ok f,source_gone live e f,
   .normal (created live ok f) ⟨.skip empty,rfl⟩,
   (result_size a e f).trans (congrArg some empty),rfl,rfl,
   show outputBuffer ≠ sourceBuffer by decide,(TypedArrayDetach.species _).1⟩

theorem distinct_failures (created : Stage a e f (.normal (result a e f))) :
    ¬ Stage a e f .typeError := by
  intro bad
  cases TypedArrays.Species.unique created bad
end JsProof.Test262.TypedSliceDetach
