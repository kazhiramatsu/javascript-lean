import FlowTypedSetStoreHistory
import FlowTypedSetGateLookup

/-! Splitting at an intermediate observation yields both a readable
earlier image and the exact byte history input to the later writes.
A choice of bit patterns for the whole run also applies to its prefix. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStoreComposition
open TypedSetStore
open Objects.TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open ByteConversions (Column)
open Objects.DataViews (History)
open TypedColumnPlans (writes writes_iff)
variable {e : Element} {f : Factory} {le : Bool} {w : Witness} {xs : Column}
  {a : Edit} {es : Edits} {log prior : History}
open TypedSetGateComposition (Linked linked_iff)
open TypedArrayFactoryComposition (build build_iff actual)
open TypedStaticStore (record layout)
open Objects.DataViews (Admits)
variable {future : Edits}

def appendEdits (w : Witness) (le : Bool) (xs : Column) : Edits → Code History Unit
  | [] => .done ()
  | x::rest => (appendEdits w le xs rest).bind fun _ =>
      require (x.index < xs.length) <| assertResult (writes w le x.index [x.scalar]) [x.value]

theorem split_iff :
    Trace (replay w le xs (future ++ es)) [] () log ↔
    ∃ old, Trace (replay w le xs es) [] () old ∧
      Trace (appendEdits w le xs future) old () log := by
  induction future generalizing log with
  | nil =>
    rw [List.nil_append,appendEdits]
    constructor
    · exact fun ran => ⟨log,ran,.refl⟩
    · rintro ⟨old,first,tail⟩
      cases Flow.VM.execution_iff.mp tail
      exact first
  | cons x future ih =>
    rw [List.cons_append,step_iff,appendEdits]
    constructor
    · rintro ⟨mid,head,fits,write⟩
      obtain ⟨old,first,next⟩ := ih.mp head
      exact ⟨old,first,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
        ⟨(),mid,Flow.VM.execution_iff.mp next,Flow.VM.execution_iff.mp
          (valid_iff.mpr ⟨fits,assert_iff.mpr (writes_iff.mpr write)⟩)⟩)⟩
    · rintro ⟨old,first,rest⟩
      obtain ⟨⟨⟩,mid,next,write⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp rest)
      obtain ⟨fits,wrote⟩ := valid_iff.mp (Flow.VM.execution_iff.mpr write)
      exact ⟨mid,ih.mpr ⟨old,first,Flow.VM.execution_iff.mpr next⟩,
        fits,writes_iff.mp (assert_iff.mp wrote)⟩

theorem earlier (ran : Trace (replay w le xs (future ++ es)) [] () log) :
    ∃ old, Trace (replay w le xs es) [] () old ∧
      Trace (appendEdits w le xs future) old () log ∧
      Readable w le (image xs es) old ∧ ∀ pick, Admits pick log → Admits pick old := by
  obtain ⟨old,head,tail⟩ := split_iff.mp ran
  obtain ⟨other,earlier,admitOld⟩ := (replay_iff.mp ran).prefixes (es:=es)
  have same : old = other := by
    have left := Flow.Linear.trace_iff.mp head
    have right := Flow.Linear.trace_iff.mp (replay_iff.mpr earlier)
    exact (congrArg Prod.snd (Option.some.inj (left.symm.trans right)))
  subst other
  exact ⟨old,head,tail,earlier.readable,admitOld⟩

def Built (xs : Column) (es : Edits) (e : Element) (f : Factory) :=
  Trace (build (.via xs.length) e f) () (actual (.via xs.length) e f) () ∧
  (∀ cap, Linked (layout xs.length e f) cap) ∧
  (record xs.length e f).length = some xs.length ∧
  ∀ le, ∃ log, Trace (replay (record xs.length e f) le xs es) [] () log

theorem built_iff : Built xs es e f ↔ Concrete xs es e f := by
  rw [Built,build_iff,and_iff_left rfl]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨a,fun cap => linked_iff.mp (b cap),c,fun le =>
      (exists_congr (fun _ => replay_iff)).mp (d le)⟩
  · intro ok
    exact ⟨ok.allocated,fun cap => linked_iff.mpr (ok.methods cap),ok.length,fun le =>
      (exists_congr (fun _ => replay_iff)).mpr (ok.replay le)⟩

end JsProof.Test262.TypedSetStoreComposition
