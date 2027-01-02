import FlowResizeSpanEffect
import FlowResizeLengthCreate
import FlowTypedSpeciesReturn
import Test262TypedRABOffset

/-! Distinguish the exposed byteOffset of an unavailable view from
its actual internal offset. The result shares the same buffer and
uses the latter offset in the original species argument list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOffset
open TypedRABOffset (Want extent clipped restore)
open Objects.Resizable (Block resized)
open TypedArrayStates (bufferId targetId)
open TypedRABCallback (source home selected)
open TypedSpecies (resultId)
open TypedArrayBrands (number)
open TypedStorage (Returned returned_iff)
open TypedRABSpan (request)
open ResizeLength (Built built_iff)
open TypedSpeciesComposition (allocate allocate_iff)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABOffset.Program} {b : Block} {c : Option Nat} {q : Want}

structure Captured (p : TypedRABOffset.Program) (c : Option Nat) : Prop where
  visible : Returned ((p.shape c).layout .int8) (.live 0) .byteOffset (number 0)
  internal : (p.gone c).view.offset = p.offset
  empty : (p.gone c).length = none
  hook : ResizeSpan.Converted p.edit
  snapshot : ResizeSpan.Captured p.edit (p.gone c) (request .subarray 0 (.first .omitted)) (clipped c)
  speciesArgs : (clipped c).arguments (p.gone c).view .subarray = p.args c

theorem captured_iff : Captured p c ↔ TypedRABOffset.Captured p c :=
  ⟨fun h => ⟨returned_iff.mp h.visible,h.internal,h.empty,ResizeSpan.converted_iff.mp h.hook,
      ResizeSpan.captured_iff.mp h.snapshot,h.speciesArgs⟩,
   fun h => ⟨returned_iff.mpr h.visible,h.internal,h.empty,ResizeSpan.converted_iff.mpr h.hook,
      ResizeSpan.captured_iff.mpr h.snapshot,h.speciesArgs⟩⟩

def construct (p : TypedRABOffset.Program) (c : Option Nat) :=
  allocate 2 (p.args c) {p.target c with id:=resultId} id (source (p.gone c))

structure ResultView (p : TypedRABOffset.Program) (c : Option Nat) (q : Want) : Prop where
  receiver : Built (p.shape c) .int8 p.capacity
  before : Captured p c
  construct : Built (p.shape (extent c)) .int8 p.capacity
  species : Trace (ResizeOffset.construct p c) (home false)
    (.normal {p.target c with id:=resultId}) (selected false)
  internal : (p.target c).length = some q.length
  aliases : (p.target c).view.buffer = (p.gone c).view.buffer
  offset : Returned ((p.shape (extent c)).layout .int8) (.live p.capacity)
    .byteOffset (number q.offset)
  count : Returned ((p.shape (extent c)).layout .int8) (.live p.capacity)
    .length (number q.length)

theorem result_iff : ResultView p c q ↔ TypedRABOffset.ResultView p c q :=
  ⟨fun h => ⟨built_iff.mp h.receiver,captured_iff.mp h.before,built_iff.mp h.construct,
      allocate_iff.mp (Flow.VM.execution_iff.mp h.species),h.internal,h.aliases,
      returned_iff.mp h.offset,returned_iff.mp h.count⟩,
   fun h => ⟨built_iff.mpr h.receiver,captured_iff.mpr h.before,built_iff.mpr h.construct,
      Flow.VM.execution_iff.mpr (allocate_iff.mpr h.species),h.internal,h.aliases,
      returned_iff.mpr h.offset,returned_iff.mpr h.count⟩⟩

theorem length (h : ResultView p c q) : q.length = (extent c).getD (p.capacity - p.offset) :=
  (result_iff.mp h).project

end JsProof.Test262.ResizeOffset
