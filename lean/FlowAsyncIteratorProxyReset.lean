import FlowAsyncIteratorProxyJobs
import Test262AsyncIteratorProxyReset

/-! Between runs only the log is carried across. Its value comes from
the actual splice result. Fresh initialization in the old judgment is
justified by the proved shape of this cleared array. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorProxyComposition
open AsyncIteratorProxy
open AsyncIteratorCopy (World Ready Handler listen delivered success nextSync withHeap start plan convert)
open AsyncIteratorCopyComposition (Action)
open AsyncIteratorObserve (logId freshLog ArrayContents)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def Segment (log : Objects.Object) (p : Trial) (t : World) : Prop :=
  ∃ c r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (prepare p log) ())
    (Flow.VM.start (.done (c,r)) ()) ∧
    FromSyncComposition.Checked (handles c p) (launch c p) p.valid 80 (start r) t

theorem segment_iff {p : Trial} {t : World} : Segment freshLog p t ↔ Finished p t := by
  constructor
  · rintro ⟨c,r,init,run⟩
    rw [Flow.Linear.Query.trace, prepare_eq] at init
    obtain ⟨s,jobs,ready,tail⟩ := FromSyncComposition.checked_iff.mp run
    exact ⟨c,s,jobs,launch_iff.mpr ⟨r,init,ready⟩,tail⟩
  · rintro ⟨c,s,jobs,first,tail⟩
    obtain ⟨r,init,ready⟩ := launch_iff.mp first
    refine ⟨c,r,?_,FromSyncComposition.checked_iff.mpr ⟨s,jobs,ready,tail⟩⟩
    rw [Flow.Linear.Query.trace,prepare_eq]; exact init

def splice : Flow.Linear.Code Memory Unit :=
  .read fun h => fetch (ArrayUpdate.invoke edit h clear 32) fun
    | (.normal (.object _),t) =>
      .write t (.read fun now => insist (decide (now.node logId = some freshLog)) (.done ()))
    | _ => .blocked "log splice"

theorem splice_eq (h : Memory) : store splice h = cleanup h := by
  rw [splice,store_read,cleanup]
  apply store_lookup; rintro ⟨out,t⟩
  cases out with
  | normal v =>
    cases v with
    | object =>
      dsimp only
      rw [store_write,store_read,store_test]; rfl
    | _ => rfl
  | _ => rfl

def Clear (h t : Memory) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start splice h) (Flow.VM.start (.done ()) t)

theorem clear_iff {h t : Memory} : Clear h t ↔ cleanup h = some t := by
  rw [Clear,Flow.VM.execution_iff,Flow.Linear.store_iff,splice_eq]

theorem Clear.post {h t : Memory} (ok : Clear h t) :
    t.node logId = some freshLog ∧
    ∃ i work, ArrayUpdate.Executes edit h clear (.normal (.object i),t) work :=
  cleared (clear_iff.mp ok)

end JsProof.Test262.AsyncIteratorProxyComposition
