import FlowAsyncElementsUpdates

/-! verifyProperty writes the trial value, restores the value, then
    deletes the method. Reinstall it in the resulting heap and verify
    the method obtained from the original receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open AsyncElements (Entry key functionAt methodSlot unlikely removed)
open Classes.WithProperties (trip trip_probe)
variable {h t u : Store}

def restore (e : Entry) : ProgramStep Unit :=
  fetch e.target.id fun i =>
  fetch (fun s => s.node i) fun o =>
  choose (functionAt (o.own (.string key))) fun id =>
    require o.extensible <|
    (PropertyFlow.exercise i (.string key) unlikely).bind fun _ =>
    .read fun deleted =>
      let k := Key.string key
      let next := deleted.setNode i ((removed o k id).put k (methodSlot id))
      .write next <|
      fetch (WithProperties.Reference.read ⟨e.receiver,"m"⟩) fun observed =>
        require (Properties.same observed (.object id)) (.done ())

theorem restore_exact (e : Entry) : Updates (restore e) h (e.restore h) := by
  unfold restore AsyncElements.Entry.restore
  apply Updates.read
  apply Updates.choose
  intro i
  apply Updates.read
  apply Updates.choose_with
  intro o node
  apply Updates.choose_with
  intro id slot
  apply Updates.require
  have done (u : Store) := PropertyFlow.exercise_iff (t:=u)
    (trip_probe PropertyFlow.hostile node (AsyncElements.functionAt_slot slot) unlikely)
  intro t
  rw [Runs.bind_iff]
  let deleted := trip h i o (.string key) (.object id) unlikely false
  let next := AsyncElements.redefined h i o key id
  have readback : Updates
      (fetch (WithProperties.Reference.read ⟨e.receiver,"m"⟩) fun observed =>
        require (Properties.same observed (.object id)) (.done ()))
      next (do
        let observed ← WithProperties.Reference.read ⟨e.receiver,"m"⟩ next
        guard (Properties.same observed (.object id))
        return next) :=
    Updates.read (Updates.choose _ fun _ => Updates.require _ Updates.done)
  constructor
  · rintro ⟨⟨⟩,u,check,tail⟩
    have same : deleted = u := (done u).mp check
    subst u
    rw [Runs.read_iff,Runs.write_iff] at tail
    exact readback.mp tail
  · intro ok
    exact ⟨(),deleted,(done deleted).mpr rfl,.read (.write (readback.mpr ok))⟩

theorem restored {e : Entry} (run : Runs machine (restore e) h () t) :
    e.Recovered h t :=
  AsyncElements.Entry.recovered ((restore_exact e).mp run)

end JsProof.Test262.AsyncElementsComposition
