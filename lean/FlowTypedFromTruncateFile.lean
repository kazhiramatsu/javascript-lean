import FlowTypedFromTruncatePort
import FlowTypedStaticEditRead
import FlowTypedStorageGetter
import FlowTypedCtorNewData
import FlowLinearFetch

/-! Bind the retained third value and the empty source to one final
heap. Reads use the resulting byte image for both platform orders. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromTruncateComposition
open TypedFromTruncate
open TypedFromEdit (Memory State emit unsupported)
open TypedStaticGate.Id (src typed fromFn arrayProto)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence fetch require onBlocked resume_effect)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedSequencePlans (Handler)
variable {h t : Memory} {p : TypedFromTruncate.Program} {le : Bool} {z : End State}
open TypedCtorNewComposition (expect expect_iff)
open TypedStaticEditComposition (Rows rows_iff)
open TypedIntrinsic (Read trace_iff)
open Objects (Calls)
open Objects.Assign (indexKey)

def CheckedSource (p : TypedFromTruncate.Program) :=
  Trace (fetch (Objects.Arrays.literal (some arrayProto) ((list p).map some)) .done) () (input p) () ∧
  Trace (expect ((initial p).node src = some (input p))) () () () ∧
  ∀ cb : Calls State, let h := initial p
    Read cb h typed (key "from") h.nodes.length (.normal (.object fromFn)) h ∧
    Read cb h box Objects.Conversion.valueOfKey h.nodes.length (.normal (.object fn)) h

theorem source_iff : CheckedSource p ↔ Lookup p := by
  rw [CheckedSource,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_done,and_iff_left rfl,expect_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun _ =>
    and_congr trace_iff trace_iff))

theorem empty_iff : Trace (expect (removed h = true)) () () () ↔ Emptied h := by
  rw [expect_iff]
  constructor
  · exact emptied
  · rintro ⟨o,found,checks⟩
    rw [removed,found]; exact decide_eq_true checks

def Case (p : TypedFromTruncate.Program) (le : Bool) (z : End State) :=
  Called p le z ∧ Trace (expect (Completed p le z)) () () () ∧
  Trace (expect (removed z.heap = true)) () () () ∧
  TypedStorage.Returned projection z.heap.extra.dest.capacity .length (number p.size) ∧
  Rows z.heap.extra.dest (layout le z.heap) 0 p.expected

theorem case_iff : Case p le z ↔ Facts p le z := by
  rw [Case,called_iff,expect_iff,empty_iff,TypedStorage.returned_iff,rows_iff]
  exact ⟨fun ⟨m,n,r,s,t⟩ => ⟨m,n,r,s,t⟩,fun x => ⟨x.called,x.trace,x.deleted,x.length,x.values⟩⟩

def Checked (p : TypedFromTruncate.Program) :=
  Trace (expect (Domain p)) () () () ∧ CheckedSource p ∧ ∀ le, ∃ z, Case p le z

theorem checked_iff : Checked p ↔ Passed p := by
  rw [Checked,expect_iff,source_iff]
  constructor
  · rintro ⟨size,look,orders⟩
    refine ⟨size,look,?_⟩
    intro le
    obtain ⟨z,r⟩ := orders le
    exact ⟨z,case_iff.mp r⟩
  · intro h
    refine ⟨h.inputs,h.lookup,?_⟩
    intro le
    obtain ⟨z,r⟩ := h.orders le
    exact ⟨z,case_iff.mpr r⟩

theorem retained (ok : Checked p) (le : Bool) :
    ∃ z, Called p le z ∧ Emptied z.heap ∧ ∀ cb fuel,
      TypedStorage.Read cb (z.heap.extra.dest.snap (layout le z.heap)) z.heap
        (indexKey 2) (.object (target z.heap)) fuel (.normal (number p.right)) z.heap := by
  obtain ⟨z,r,s,read⟩ := TypedFromTruncate.retained (checked_iff.mp ok) le
  exact ⟨z,called_iff.mpr r,s,fun cb fuel => TypedStorage.read_iff.mpr (read cb fuel)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedFromTruncate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedFromTruncate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedFromTruncateComposition
