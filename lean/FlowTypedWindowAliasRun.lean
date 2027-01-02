import FlowTypedWindowAliasAnswer
import FlowTypedSetCopyRead
import FlowTypedCallbackInit

/-! Each helper visit holds the initialized store fixed through
species selection and checks both the source and result afterward. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAliasComposition
open TypedWindowAlias
open TypedWindow (op output post rebase)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Method Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original resultId sourceBuffer)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open ByteConversions (Column)
open Values (Datum)
variable {e : Element} {f : Factory} {w : Witness} {cut : Span} {m : Method}
  {a : Input} {q : Probe} {le added : Bool} {mem h t : Bytes} {x y : Datum}
  {xs ys zs : Column} {i : Nat}
open TypedWindowComposition (find Inherited find_iff issue issue_iff Moved moved_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedFill (Initialized initialized_iff)
open TypedSetCopyComposition (read contents_iff)
open TypedArrayStates (bufferId)

def Stages (a : Input) (q : Probe) (e : Element) (f : Factory)
    (le : Bool) (mem : Bytes) :=
  let w := original a e f
  let cut := window a q f
  let bytes := finalStore a q e f mem
  Initialized a.sample e f le mem ∧
    Inherited (a.sample.request.layout e f) (op q.method) ∧
    (∃ t, Trace (issue .absent w q.request) TypedWindow.initial (.normal cut) t) ∧
    Objects.TypedArrays.Window.Bound cut a.cells.length ∧
    Shape q.added ∧ Built w cut q.method q.added ∧
    Moved w cut a.cells.length (rebase mem) q.method ∧
    Trace (expect ((output w cut q.method).length = some (a.cells.length - q.start))) () () () ∧
    (∀ i, bytes sourceBuffer i = mem bufferId i) ∧
    Trace (read w le bytes 0 a.cells) () () ()

theorem stages_iff :
    (Trace (find e (op q.method)) () () () ∧ Stages a q e f le mem) ↔
      Executed a q e f le mem := by
  constructor
  · rintro ⟨found,init,entry,⟨t,run⟩,bound,descriptor,built,moved,size,stable,read⟩
    exact ⟨initialized_iff.mp init,find_iff.mp ⟨found,entry⟩,⟨t,issue_iff.mp run⟩,
      bound,shape_iff.mp descriptor,built_iff.mp built,moved_iff.mp moved,expect_iff.mp size,
      stable,contents_iff.mp read⟩
  · intro ok
    obtain ⟨found,entry⟩ := find_iff.mpr ok.found
    obtain ⟨t,run⟩ := ok.cast
    exact ⟨found,initialized_iff.mpr ok.prepared,entry,⟨t,issue_iff.mpr run⟩,
      ok.bounds,shape_iff.mpr ok.metadata,built_iff.mpr ok.created,moved_iff.mpr ok.moved,
      expect_iff.mpr ok.size,ok.stable,contents_iff.mpr ok.source⟩

def Conditions (a : Input) (q : Probe) (e : Element) (f : Factory) :=
  ∀ le, ∃ mem, Stages a q e f le mem ∧ Compared a e f le mem q

theorem conditions_iff :
    (Trace (find e (op q.method)) () () () ∧ Conditions a q e f) ↔
      ∀ le, ∃ mem, Executed a q e f le mem ∧ Answered a e f le mem q := by
  constructor
  · rintro ⟨found,checks⟩ le
    obtain ⟨mem,run,seen⟩ := checks le
    exact ⟨mem,stages_iff.mp ⟨found,run⟩,compared_iff.mp seen⟩
  · intro all
    refine ⟨?_,?_⟩
    · obtain ⟨_,ran,_⟩ := all false
      exact (stages_iff.mpr ran).1
    · intro le
      obtain ⟨mem,ran,answer⟩ := all le
      exact ⟨mem,(stages_iff.mpr ran).2,compared_iff.mpr answer⟩

end JsProof.Test262.TypedWindowAliasComposition
