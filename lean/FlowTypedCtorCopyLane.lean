import FlowTypedCtorCopyOctets
import FlowTypedFillBytes
import FlowLinearFetch
import FlowLinearIsolate
import Test262TypedCtorCopyBytes

/-! A different element type uses a numeric read and native write
per element. The same formal byte order is threaded through both
spans. Relational final stores match the VM at every byte. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorCopyComposition
open TypedCtorCopy
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Copy (Path Route target geometry plan plan_iff normal)
open Objects.TypedArrays.Transfer (lane rawCopy)
open Objects.DataViews (Bytes zeros)
open TypedArrayResize (format)
open TypedFill (Same)
open TypedArrayFamily (Factory Features)
open DataViewFlow (Trace)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open Flow (Runs)
variable {w dst : Witness} {le : Bool} {d e : Element} {f : Factory}
  {n i : Nat} {h k s t : Bytes} {p : TypedCtorCopy.Program}
open Flow.Linear (fetch_runs)

theorem same_read (ok : Same s t) (w : Witness) (le : Bool) (i : Nat) :
    readAt w le i s = readAt w le i t := by
  rw [readAt,readAt,TypedFill.same_read ok]

def convert (src dst : Witness) (le : Bool) : Nat → Nat → Code Bytes Unit
  | _,0 => .done ()
  | i,n+1 =>
    .read fun h =>
      fetch ((format dst.view.element).encode (readAt src le i h)) fun encoded =>
        .write ((lane dst.view le i).write encoded.1 h) (convert src dst le (i+1) n)

theorem converted (run : Runs machine (convert w dst le i n) h () k) :
    Converted w dst le i n h k := by
  induction n generalizing i h with
  | zero => rw [convert] at run; cases run; exact .done
  | succ n ih =>
    rw [convert,Runs.read_iff,fetch_runs] at run
    obtain ⟨⟨word,nan⟩,enc,tail⟩ := run
    exact .step rfl enc ((lane dst.view le i).stores word h) (ih (Runs.write_iff.mp tail))

theorem realize (ok : Converted w dst le i n h k) (same : Same s h) :
    ∃ last, Runs machine (convert w dst le i n) s () last ∧ Same last k := by
  induction ok generalizing s with
  | done => exact ⟨_,.done,same⟩
  | step read enc writes _ ih =>
    obtain ⟨last,rest,linked⟩ := ih (TypedFill.same_write same writes)
    refine ⟨last,?_,linked⟩
    rw [convert,Runs.read_iff,fetch_runs,same_read same,read]
    exact ⟨_,enc,.write rest⟩

theorem convert_append {m : Nat} :
    Trace (convert w dst le i (n+m)) h () k ↔
      ∃ mid, Trace (convert w dst le i n) h () mid ∧ Trace (convert w dst le (i+n) m) mid () k := by
  induction n generalizing i h with
  | zero =>
    rw [Nat.zero_add,convert]
    constructor
    · intro all
      exact ⟨_,.refl,all⟩
    · rintro ⟨_,start,all⟩
      cases Flow.VM.execution_iff.mp start
      exact all
  | succ n ih =>
    rw [Nat.succ_add]
    constructor
    · intro all
      rw [Trace,Flow.VM.execution_iff,convert,Runs.read_iff,fetch_runs] at all
      obtain ⟨pair,enc,wrote⟩ := all
      obtain ⟨mid,earlier,last⟩ := ih.mp (Flow.VM.execution_iff.mpr (Runs.write_iff.mp wrote))
      refine ⟨mid,?_,?_⟩
      · rw [Trace,Flow.VM.execution_iff,convert,Runs.read_iff,fetch_runs]
        exact ⟨pair,enc,.write (Flow.VM.execution_iff.mp earlier)⟩
      · rw [Nat.add_succ,← Nat.succ_add]
        exact last
    · rintro ⟨mid,earlier,last⟩
      rw [Trace,Flow.VM.execution_iff,convert,Runs.read_iff,fetch_runs] at earlier ⊢
      obtain ⟨pair,enc,wrote⟩ := earlier
      rw [Nat.add_succ,← Nat.succ_add] at last
      exact ⟨pair,enc,.write (Flow.VM.execution_iff.mp (ih.mpr
        ⟨mid,Flow.VM.execution_iff.mpr (Runs.write_iff.mp wrote),last⟩))⟩

end JsProof.Test262.TypedCtorCopyComposition
