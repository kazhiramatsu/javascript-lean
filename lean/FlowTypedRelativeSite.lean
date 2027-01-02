import FlowTypedRelativeSequence
import FlowTypedColumnPrepare
import FlowTypedRangeLookup
import FlowLinearFetch

/-! Preserve sparse literal holes until constructor iteration. Run the
same method on each initialized view and each admitted byte encoding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelativeComposition
open TypedRelative
open GeneratorMeta (V str)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements fetch require)
open DataViewFlow (Trace)
variable {a : Snapshot} {e : Element} {f : Factory} {hook : Option TypedRelative.Hook}
  {h t : TypedRelative.Memory} {b : TypedRelative.Batch} {p : TypedRelative.Program}
  {floating : Bool} {q : TypedRelative.Query} {qs rest : List TypedRelative.Query}
open TypedArrayResize (format)
open TypedArraySetup (Request)
open TypedColumnPlans (prepare prepared_iff)
open TypedRangeComposition (member member_iff Linked)
open Objects.DataViews (Admits)

def build (b : TypedRelative.Batch) : Code TypedRelative.Memory Objects.Object :=
  fetch (Objects.Arrays.literal (some arrayProto) (b.items.map fun v => v.map Objects.Value.primitive))
    fun o => .read fun h => require (h.node source = some o) (.done o)

theorem build_iff : Trace (build b) b.start (literal b.items) b.start ↔
    b.start.node source = some (literal b.items) ∧
    Objects.Arrays.literal (some arrayProto) (b.items.map fun v => v.map Objects.Value.primitive) =
      some (literal b.items) := by
  rw [build,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨o,built,step⟩
    rw [Flow.Runs.read_iff,Flow.Linear.require_iff] at step
    obtain ⟨node,done⟩ := step
    cases done
    exact ⟨node,built⟩
  · rintro ⟨node,built⟩
    exact ⟨_,built,.read (Flow.Linear.require_iff.mpr ⟨node,.done⟩)⟩

def Site (b : TypedRelative.Batch) (f : Factory) (e : Element) :=
  Trace (build b) b.start (literal b.items) b.start ∧
  (∀ i x, ByteConversions.atIndex b.raw i = some x →
    (literal b.items).own (Objects.Assign.indexKey i) = some (.fresh (.primitive x)) ∨
    ((literal b.items).own (Objects.Assign.indexKey i) = none ∧ x = .undef)) ∧
  ((bytes e.name).take 5 == bytes "Float") = (format e).floating ∧
  Linked "at" method ((Request.via b.raw.length).layout e f) (.live (b.raw.length*e.bytes)) ∧
  ∀ le, ∃ xs log, Trace (prepare b.raw e f le) () (xs,log) () ∧
    (∃ pick, Admits pick log) ∧ ∀ pick, Admits pick log →
      Executed b (TypedColumn.image true b.raw e f le pick log) (format e).floating

theorem site_iff : (Trace (member "at" method e) () () () ∧ Site b f e) ↔ Prepared b e f := by
  rw [Site,build_iff]
  constructor
  · rintro ⟨linked,⟨seen,built⟩,values,named,lookup,all⟩
    refine ⟨seen,built,values,named,member_iff.mp ⟨linked,lookup⟩,?_⟩
    intro le
    obtain ⟨xs,log,written,adm,run⟩ := all le
    exact ⟨xs,log,prepared_iff.mp written,adm,fun pick h => executed_iff.mp (run pick h)⟩
  · intro old
    obtain ⟨linked,lookup⟩ := member_iff.mpr old.method
    refine ⟨linked,⟨old.literalNode,old.array⟩,old.values,old.floatName,lookup,?_⟩
    intro le
    obtain ⟨xs,log,written,adm,run⟩ := old.memory le
    exact ⟨xs,log,prepared_iff.mpr written,adm,fun pick h => executed_iff.mpr (run pick h)⟩

end JsProof.Test262.TypedRelativeComposition
