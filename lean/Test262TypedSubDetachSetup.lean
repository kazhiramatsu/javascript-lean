import Test262TypedSpeciesDefaultCreate
import Test262TypedGetterObserve
import ObjectTypedWindowPrepare

/-!
The helper argument counts elements, including on the resizable paths.
The caller requests twice the element width, then explicitly selects a
one-element region at a nonzero byte offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Prepared)
open TypedArrays.Species (Arguments number Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh fresh_length)


def source (e : Element) := Request.region (2 * e.bytes) e.bytes 1
def sample (e : Element) : Witness :=
  ⟨0,⟨e,sourceBuffer,e.bytes,some 1⟩,.live ((source e).capacity e)⟩

theorem admissible (e : Element) : (source e).ok e = true := by cases e <;> rfl

theorem length_one (e : Element) : (sample e).length = some 1 := by
  have fits : (sample e).view.Fits ((source e).capacity e) :=
    TypedArraySetup.in_bounds (admissible e) .buffer
  exact TypedArrays.live_length (i:=0) fits

structure Initial (e : Element) (f : Factory) : Prop where
  width : TypedGetter.Width e
  exactSize : TypedGetter.Exact (2*e.bytes)
  total : (source e).capacity e = (2*e.bytes)*e.bytes
  region : Built (source e) e f
  length : (sample e).length = some 1
  inherited : TypedSpecies.Inherited ((source e).layout e f) .subarray
  made : Built (.direct 0) e .passthrough
  other : (fresh e 0).length = some 0 ∧ (fresh e 0).view.buffer ≠ (sample e).view.buffer

theorem ready {f : Factory} {flags : Features}
    (hit : f ∈ TypedArraySetup.factories .buffers flags) (e : Element) : Initial e f :=
  ⟨TypedGetter.width _,TypedGetter.exact_width (n:=2) (by unfold TypedGetter.Small;decide) e,rfl,
    TypedArraySetup.built (admissible e) (flags:=flags) hit,length_one _,
    TypedSpecies.lookup _ _,TypedArraySetup.built (flags:=⟨false,false,false⟩)
      (by rfl) (by decide),fresh_length _ _,by change outputBuffer ≠ sourceBuffer; decide⟩
end JsProof.Test262.TypedSubDetach
