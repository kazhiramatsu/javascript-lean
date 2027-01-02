import FlowTypedSubDetachCreate
import FlowTypedSliceDetachInstall
import FlowTypedSetSlotsGetter

/-! Preserve slot information across detachment and validate the
constructed result, whose object identity differs from the receiver
allocated for the constructor body. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetachComposition
open TypedSubDetach
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Species (Arguments number)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedIntrinsic (dispatch dispatches)
variable {p : TypedSubDetach.Program} {e : Element} {f : Factory} {n : Nat}
  {v : V} {h t : Memory}
open TypedSliceDetachComposition (Allocated allocated_iff)
open TypedWindowComposition (find find_iff Inherited)
open TypedSpeciesComposition (edit edit_iff)
open TypedSetSlotsComposition (put put_iff)
open TypedArrayFactoryComposition (detachView release)
open TypedCtorNewComposition (expect expect_iff)

def Created (p : TypedSubDetach.Program) (e : Element) :=
  Trace (Flow.SpeciesSelection.select choice (dispatch inert) 0)
    (detach initial) (.normal customId) (detach initial) ∧
  TypedIntrinsic.Read inert (detach initial) customId (key "prototype") 2
    (.normal (.object protoId)) (detach initial) ∧
  ((detach initial).node receiverId = none ∧
    (final p e).node receiverId = some {prototype:=some protoId} ∧ receiverId ≠ resultId) ∧
  Trace (expect ((arguments p e).values = expected p e)) () () () ∧
  load e (final p e) sourceBuffer = .detached ∧
  Trace (invoke p e) initial (.normal (fresh e 0)) (final p e) ∧
  (final p e).extra.log = [.valueOf (.object argument),.detach sourceBuffer,
    .produce customId receiverId (expected p e)]

theorem created_iff (saved : Trace (prepare p e) initial (.normal (window p)) (detach initial)) :
    Created p e ↔ Creation p e := by
  rw [Created,after_end saved,produce_iff,expect_iff,TypedIntrinsic.trace_iff,Trace,
    Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff (ops:=choice) (dispatches inert),
    Objects.SpeciesConstructor.run_iff]
  exact ⟨fun ⟨q,r,b,u,h,ret,z⟩ => ⟨q,r,b,u,h,ret,z⟩,
    fun ok => ⟨ok.selected,ok.prototype,ok.allocated,ok.reported,ok.detached,ok.returned,ok.events⟩⟩

def Prepared :=
  TypedArrayIndex.Classified Objects.SpeciesConstructor.ctorKey .ordinary ∧
    base.node 3 = some {} ∧ Trace (put symbol newField) {} () literal ∧
    Trace (edit (.write .own (.object 3))) filled () stored

theorem installed_iff : Prepared ↔ Installed := by
  rw [Prepared,put_iff,Trace,Flow.VM.execution_iff,edit_iff]
  exact ⟨fun ⟨q,r,b,h⟩ => ⟨q,r,b,h⟩,fun ok => ⟨ok.ordinary,ok.empty,ok.defined,ok.assigned⟩⟩

def Source (e : Element) (f : Factory) :=
  TypedGetter.Width e ∧ TypedGetter.Exact (2*e.bytes) ∧
    (source e).capacity e = (2*e.bytes)*e.bytes ∧
    Allocated (source e) e f ∧ (sample e).length = some 1 ∧
    Inherited ((source e).layout e f) .subarray ∧
    Allocated (.direct 0) e .passthrough ∧
    (fresh e 0).length = some 0 ∧ (fresh e 0).view.buffer ≠ (sample e).view.buffer

theorem source_iff : (Trace (find e .subarray) () () () ∧ Source e f) ↔ Initial e f := by
  constructor
  · rintro ⟨get,width,size,total,made,len,link,empty,other⟩
    exact ⟨width,size,total,allocated_iff.mp made,len,find_iff.mp ⟨get,link⟩,
      allocated_iff.mp empty,other⟩
  · intro ok
    obtain ⟨get,link⟩ := find_iff.mpr ok.inherited
    exact ⟨get,ok.width,ok.exactSize,ok.total,allocated_iff.mpr ok.region,ok.length,
      link,allocated_iff.mpr ok.made,ok.other⟩

def Gone (e : Element) (f : Factory) :=
  Trace (detachView ((source e).layout e f)) (.live ((source e).capacity e)) () .detached ∧
    current e initial = sample e ∧ (current e (detach initial)).capacity = .detached ∧
    (current e (detach initial)).byteOffset = 0 ∧
    (current e (detach initial)).view = (sample e).view ∧
    (current e (detach initial)).view.offset = e.bytes

theorem gone_iff : Gone e f ↔ DetachedSource e f := by
  rw [Gone,release]
  exact ⟨fun ⟨⟨host,_⟩,before,off,hidden,same,saved⟩ => ⟨host,before,off,hidden,same,saved⟩,
    fun ok => ⟨⟨ok.host,rfl⟩,ok.before,ok.after,ok.hidden,ok.sameSlots,ok.saved⟩⟩

end JsProof.Test262.TypedSubDetachComposition
