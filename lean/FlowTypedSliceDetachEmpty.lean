import FlowTypedSliceDetachStage

/-! A successful construction for a zero count skips source
revalidation. The two buffer getters still expose distinct backing
objects even though the original now has a detached capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetachComposition
open TypedSliceDetach
open TypedSpecies (initial resultId sourceBuffer outputBuffer)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Span Transfer)
open Objects.TypedArrays.Species (Arguments)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {a b : Task} {e : Element} {f : Factory} {h t : History}
open TypedArrayStates (Layout target bufferId)
open TypedArrayBrandComposition (method method_eq)
open TypedArrayFamily (address projection)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayDetach (ctor)
variable {l : Layout} {cap : Capacity}

def Buffer (l : Layout) (cap : Capacity) :=
  let h := l.store cap
  Trace (method target [] .buffer) h (.returned (.object bufferId)) h

theorem buffer_iff :
    Buffer l cap ↔ TypedArrayBrands.enter (l.store cap) target [] .buffer =
      some (.returned (.object bufferId)) := by
  unfold Buffer
  dsimp only
  rw [Trace,Flow.Linear.trace_iff,method_eq]
  cases TypedArrayBrands.enter (l.store cap) target [] .buffer with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some v =>
    exact ⟨fun hit => by cases hit; rfl,fun hit => by cases hit; rfl⟩

def Original (l : Layout) :=
  let h := projection l.kind .prototype (.named "constructor")
  let key := TypedArrayProperties.propertyKey (.named "constructor")
  ∀ fn, Trace (Flow.OrdinaryAccess.get (dispatch fn) (address .prototype l.kind) key target 1)
    h (.normal (ctor l.kind)) h

theorem original_iff : Original l ↔ TypedArrayDetach.Original l := by
  unfold Original TypedArrayDetach.Original
  dsimp only
  apply forall_congr'
  intro fn
  rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
    Objects.get_iff]

def EmptyResult (a : Task) (e : Element) (f : Factory) :=
  let dst := result a e f
  Allocates a e f (.normal dst) ∧
    (Objects.TypedArrays.Window.reload ((ops a e f).load (finalHeap a e)) (sample a e f)).outOfBounds = true ∧
    Response a e f (.normal (.empty dst)) ∧ dst.length = some 0 ∧
    Buffer (a.run.source.layout e f) .detached ∧
    Buffer (a.target.layout (a.hook.kind e) f) dst.capacity ∧
    dst.view.buffer ≠ (sample a e f).view.buffer ∧ Original (a.target.layout (a.hook.kind e) f)

theorem empty_iff : EmptyResult a e f ↔ Observed a e f := by
  unfold EmptyResult
  dsimp only
  rw [allocates_iff,response_iff,buffer_iff,buffer_iff,original_iff]
  exact ⟨fun ⟨made,off,run,len,old,new,diff,ctor⟩ => ⟨made,off,run,len,old,new,diff,ctor⟩,
    fun ok => ⟨ok.destination,ok.off,ok.returned,ok.length,ok.originalBuffer,ok.newBuffer,
      ok.distinct,ok.ctor⟩⟩

end JsProof.Test262.TypedSliceDetachComposition
