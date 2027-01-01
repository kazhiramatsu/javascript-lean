import FlowAsyncFromObserve
import FlowLinearQuery

/-! A private setup program can fail before any queue exists. A
successful setup supplies the payload for the initial machine. A
separate trace then covers client operations and FIFO processing. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}
open Flow.Linear.Query (eval)
variable {R : Type} {f : Handler K S} {model : AsyncFromSync.Client K S}

def launchWith (seed : Flow.Linear.Query.Op R) (start : R → Machine K S)
    (x : Command K S) : Option (Machine K S) :=
  eval seed >>= fun r => store x (start r)

def Prepared (h : Handles f model) (seed : Flow.Linear.Query.Op R)
    (start : R → Machine K S) (x : Command K S)
    (valid : Machine K S → Bool) (n : Nat) (t : Machine K S) : Prop :=
  ∃ r, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start seed ())
        (Flow.VM.start (.done r) ()) ∧
    Checked h x valid n (start r) t

theorem prepared_iff {h : Handles f model} {seed : Flow.Linear.Query.Op R}
    {start : R → Machine K S} {x : Command K S}
    {valid : Machine K S → Bool} {n : Nat} {t : Machine K S} :
    Prepared h seed start x valid n t ↔
      ∃ u js, launchWith seed start x = some u ∧
        Reactions.Runs (AsyncFromSync.engine model) u js t ∧ js.length ≤ n ∧ valid t = true := by
  constructor
  · rintro ⟨r,init,checked⟩
    obtain ⟨u,js,first,rest⟩ := checked_iff.mp checked
    exact ⟨u,js,by rw [launchWith,Flow.Linear.Query.trace.mp init]; exact first,rest⟩
  · rintro ⟨u,js,first,rest⟩
    rw [launchWith] at first
    cases hit : eval seed with
    | none => rw [hit] at first; contradiction
    | some r =>
      rw [hit] at first
      exact ⟨r,Flow.Linear.Query.trace.mpr hit,checked_iff.mpr ⟨u,js,first,rest⟩⟩

theorem Prepared.setup {h : Handles f model} {seed : Flow.Linear.Query.Op R}
    {start : R → Machine K S} {x : Command K S} {valid : Machine K S → Bool}
    {n : Nat} {t : Machine K S} (run : Prepared h seed start x valid n t) :
    ∃ r u js, eval seed = some r ∧ Flow.Runs Flow.Linear.machine x (start r) () u ∧
      Reactions.Runs (AsyncFromSync.engine model) u js t ∧ js.length ≤ n ∧ valid t = true := by
  obtain ⟨r,init,checked⟩ := run
  obtain ⟨u,js,first,rest⟩ := checked_iff.mp checked
  exact ⟨r,u,js,Flow.Linear.Query.trace.mp init,Flow.Linear.store_iff.mpr first,rest⟩

end JsProof.Test262.FromSyncComposition
