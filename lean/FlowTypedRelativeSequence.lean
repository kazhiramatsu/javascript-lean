import FlowTypedRelativeCall
import FlowTypedRelativeAt
import FlowTypedStorageRead
import FlowTypedSetStoreHistory

/-! Index conversion and typed lookup share the counter heap.
The next query begins in the exact post-state of the previous one,
including when a TypeError was the expected answer. -/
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
open Flow.RelativeAt (typed typed_iff)
open Flow.Effect (Implements)
open TypedSetStoreComposition (assertResult assert_iff)

def inputs (a : Snapshot) (hook : Option TypedRelative.Hook) :
    Flow.IndexSearch.Methods TypedRelative.State Empty Empty where
  box _ := .blocked "no boxing on the typed path"
  has _ _ := .blocked "no existence query on the at path"
  get i key := TypedStorage.read unused a key (.object i) 2
  convert := truncate hook

theorem get_iff (a : Snapshot) (hook : Option TypedRelative.Hook) (i key) :
    Implements machine ((inputs a hook).get i key) (fun h => (ops a hook).get h i key) := by
  intro h out t
  rw [Flow.Linear.runs_iff,inputs]
  exact (congrArg (· = some (out,t)) (TypedStorage.read_effect unused a key (.object i) 2 h)).to_iff

def test (hook : Option TypedRelative.Hook) (a : Snapshot) (floating : Bool)
    (q : TypedRelative.Query) : Code TypedRelative.Memory Unit :=
  assertResult (typed (inputs a hook) a.record.length a.record.id q.arg.raw) (q.want.answer floating)

theorem test_iff : Trace (test hook a floating q) h () t ↔ Actual hook a floating h q t := by
  rw [test,assert_iff,Trace,Flow.VM.execution_iff,Actual,← Objects.TypedArrays.Relative.read_iff]
  exact typed_iff (m:=inputs a hook) (ops:=ops a hook) (get_iff a hook) (truncated hook) _ _ _

def visit (hook : Option TypedRelative.Hook) (a : Snapshot) (floating : Bool)
    (qs : List TypedRelative.Query) :=
  Flow.Series.compile (test hook a floating) qs

theorem visit_iff : Trace (visit hook a floating qs) h () t ↔ Sequence hook a floating h qs t := by
  rw [visit,Trace,Flow.VM.execution_iff]
  constructor
  · induction qs generalizing h with
    | nil =>
      intro ran
      cases ran
      exact .done
    | cons q qs ih =>
      intro ran
      obtain ⟨mid,one,tail⟩ := Flow.Series.cons.mp ran
      exact .next (test_iff.mp (Flow.VM.execution_iff.mpr one)) (ih tail)
  · intro old
    induction old with
    | done => exact .done
    | next actual _ ih =>
      exact Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp (test_iff.mpr actual),ih⟩

theorem append : Trace (visit hook a floating (qs ++ rest)) h () t ↔
    ∃ u, Trace (visit hook a floating qs) h () u ∧ Trace (visit hook a floating rest) u () t :=
  Flow.Series.trace_append

def Executed (b : TypedRelative.Batch) (a : Snapshot) (floating : Bool) :=
  ∃ t, Trace (visit b.hook a floating b.tests) b.start () t ∧ observed t b.count = true

theorem executed_iff : Executed b a floating ↔ Execution b a floating :=
  exists_congr fun _ => and_congr visit_iff Iff.rfl

end JsProof.Test262.TypedRelativeComposition
