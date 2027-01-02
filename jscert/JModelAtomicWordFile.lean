import JModelAsyncWaitCell
import JModelPipeline

/-!
Each lane starts at word zero and produces the ordered replies and the
last word. Keep the source's storage selection separate from strictness.
A file with zero actual comparisons is never a successful observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicWordFile
open Test262 Test262.AtomicCell
open TypedArrayResize (format)
open Flow.Linear (expansion)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {shared strict : Bool} {src : String} {p : AtomicCell.Program}
    {e : Objects.TypedArrays.Element} {log : Log} {n : Nat}

def Trial (p : AtomicCell.Program) (e : Objects.TypedArrays.Element) (log : Log) :=
  Flow.VM.Trace expansion (Flow.VM.start (AsyncWaitCell.exec (format e) p.code) 0)
    (Flow.VM.start (.done log.records) log.final)

theorem trial_iff : Trial p e log ↔ Executes (format e) p.code 0 log := by
  rw [Trial,Flow.VM.execution_iff,AsyncWaitCell.exec_iff]

theorem unique {other : Log} (a : Trial p e log) (b : Trial p e other) : log = other :=
  (trial_iff.mp a).unique (trial_iff.mp b)

def Evidence (p : AtomicCell.Program) (n : Nat) :=
  0 < p.probes ∧ (∀ e ∈ p.source.lanes, lane e = true ∧ ∃ log, Trial p e log) ∧
    n = p.probes

theorem evidence_iff : Evidence p n ↔ AtomicCell.Runs strict p n := by
  constructor
  · rintro ⟨pos,all,cnt⟩
    refine ⟨pos,?_,cnt⟩
    intro k mem
    obtain ⟨integer,l,trace⟩ := all k mem
    exact ⟨integer,l,trial_iff.mp trace⟩
  · intro ok
    refine ⟨ok.positive,?_,ok.probes⟩
    intro k mem
    obtain ⟨integer,l,steps⟩ := ok.each k mem
    exact ⟨integer,l,trial_iff.mpr steps⟩

theorem file : AtomicCell.PassAs shared strict src ↔
    Accepted sys s AtomicCell.lex AtomicCell.parse strict src
      (fun p => p.source.sharedStorage = shared ∧ ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,m,done⟩ => ⟨ts,b,h,r,m,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,m,k,done⟩ => ⟨ts,b,k,h,r,m,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicWordFile
