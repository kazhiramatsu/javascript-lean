import JModelAtomicResizeGate
import JModelAsyncWaitCell
import JModelPipeline

/-!
The registered draft gate checks the last byte. Execute all resize
stages and both word operations at the restored slot. A positive
published-version gate alone cannot justify touching the data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicResizeFile
open Test262 Test262.AtomicRevalidate
open Objects.TypedArrays (Element)
open TypedArrayResize (format)
open Flow.Linear (machine)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicRevalidate.Program}
    {n : Nat} {e : Element} {op : AtomicCell.Step} {log : AtomicCell.Log}

def Lane (p : AtomicRevalidate.Program) (e : Element) (op : AtomicCell.Step)
    (log : AtomicCell.Log) :=
  AtomicCell.lane e = true ∧ p.operation e = some op ∧
  (∀ q n, AtomicResizeGate.Probe p .draft q e n
    ⟨q.location e,op,q.expected,⟨q.resized e.bytes,n+1⟩⟩) ∧
  Flow.Runs machine (AsyncWaitCell.exec (format e) (pair op)) 0 log.records log.final

def Evidence (p : AtomicRevalidate.Program) (n : Nat) :=
  p.shape = true ∧ (∀ e ∈ constructors, ∃ op log, Lane p e op log) ∧ n = visits.length

theorem evidence_iff : Evidence p n ↔ AtomicRevalidate.Runs strict p n := by
  constructor
  · rintro ⟨form,all,count⟩
    refine ⟨form,?_,count⟩
    intro elem mem
    obtain ⟨step,l,kind,selected,_,exec⟩ := all elem mem
    exact ⟨kind,step,l,selected,AsyncWaitCell.exec_iff.mp exec⟩
  · intro ok
    refine ⟨ok.form,?_,ok.count⟩
    intro elem mem
    obtain ⟨kind,step,l,selected,exec⟩ := ok.each elem mem
    exact ⟨step,l,kind,selected,AtomicResizeGate.draft kind selected,
      AsyncWaitCell.exec_iff.mpr exec⟩

theorem checked (ok : Lane p e op log) : Checked p e op log := by
  obtain ⟨kind,choice,_,exec⟩ := ok
  have replay : AtomicCell.Executes (format e) (pair op) 0 log := AsyncWaitCell.exec_iff.mp exec
  have valid : Handles p e := ⟨kind,op,log,choice,replay⟩
  obtain ⟨step,l,info⟩ := valid.checked
  cases Option.some.inj (choice.symm.trans info.operands)
  have same := (info.updates true Objects.DataViews.zeros)
  have fromBytes := same.1.replay (AtomicCell.width e true)
  rw [info.actual,same.2,clean_slot] at fromBytes
  cases replay.unique fromBytes
  exact info

theorem count (ok : Evidence p n) : n = 56 := ok.2.2.trans roster.2.1

theorem file : AtomicRevalidate.Pass strict src ↔
    Accepted sys s AtomicRevalidate.lex AtomicRevalidate.parse strict src
      (fun p => ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,done⟩ => ⟨ts,b,h,r,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,k,done⟩ => ⟨ts,b,k,h,r,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicResizeFile
