import JModelAtomicStoreValues
import JModelAtomicViewFile

/-!
Store conversions and byte execution share one lowered program.
For any prior callback history, the same terminal bytes support a
coercion replay with exactly the predicted number of additional calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicStoreFile
open Test262 Test262.AtomicStoreViews
open Flow.Linear (machine)
open AtomicViews (Instruction kinds)
open Objects.DataViews (Bytes)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicStoreViews.Program} {n : Nat}

def Evidence (p : AtomicStoreViews.Program) (n : Nat) :=
  ∃ q code, Flow.Runs machine (AtomicStoreValues.prepare p.values) () q () ∧
    Flow.Runs machine (AtomicStoreValues.lower p.loop q) () code () ∧
    AtomicViewFile.Evidence (p.target code) n

theorem evidence_iff : Evidence p n ↔ AtomicStoreViews.Runs strict p n := by
  constructor
  · rintro ⟨q,code,values,ops,done⟩
    exact ⟨q,code,AtomicStoreValues.prepare_iff.mp values,
      AtomicStoreValues.lower_iff.mp ops,AtomicViewFile.evidence_iff.mp done⟩
  · rintro ⟨q,code,values,ops,done⟩
    exact ⟨q,code,AtomicStoreValues.prepare_iff.mpr values,
      AtomicStoreValues.lower_iff.mpr ops,AtomicViewFile.evidence_iff.mpr done⟩

theorem histories (ok : Evidence p n) :
    n = p.probes ∧ ∃ q code,
      Flow.Runs machine (AtomicStoreValues.prepare p.values) () q () ∧
      Flow.Runs machine (AtomicStoreValues.lower p.loop q) () code () ∧
      (code.filter Instruction.assertion).length = 2 * p.values.length ∧
      ∀ little h, ∃ t, AtomicViewFile.Memory (p.target code) little h t ∧
        ∀ log, ∃ final,
          Replay p q little (kinds p.loop.big) h log t final ∧
            (final.filter invoke).length = (log.filter invoke).length +
              (kinds p.loop.big).length * calls q := by
  obtain ⟨q,code,values,ops,trial⟩ := ok
  have init := AtomicStoreValues.prepare_iff.mp values
  have steps := AtomicStoreValues.lower_iff.mp ops
  refine ⟨trial.2.1.trans (count p init steps),q,code,values,ops,
    steps.count.trans (congrArg (2 * ·) init.count),?_⟩
  intro little h
  obtain ⟨t,mem⟩ := trial.2.2 little h
  exact ⟨t,mem,fun log => replay_visits (p := p) steps
    (AtomicViewMemory.sequence_iff.mp mem) log⟩

theorem file : AtomicStoreViews.Pass strict src ↔
    Accepted sys s AtomicStoreViews.lex AtomicStoreViews.parse strict src
      (fun p => ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicStoreFile
