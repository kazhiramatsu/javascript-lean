import Test262AsyncAtomicPollRun

/-!
Check the direct call's null binding and the self-invoking poll's empty array before subscriptions. Empty initial bindings give the same decision as the unassigned state used in later snapshots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

/-- This value is read during the very first call to the polling
function. The aggregate's empty array has length zero. -/
def Kind.binding : Kind → Option (List Text)
  | .single => none
  | .group _ => some []

def Kind.beforePoll (k : Kind) : State :=
  match k with
  | .single => ⟨enrolled .single,({} : Ledger).alloc,0,[],[],none⟩
  | .group _ => ⟨blank,{},0,[],[],some []⟩

theorem earliest (k : Kind) :
    k.beforePoll.tasks.queue = [] ∧ k.beforePoll.reply = k.binding ∧
    match k with
    | .single => k.beforePoll.archive.waiting 0 = [sleeper 0 0] ∧
        k.beforePoll.tasks.lookup 0 = some (.pending [])
    | .group _ => k.beforePoll.archive.waiting 0 = [] ∧ k.beforePoll.tasks.fresh = 0 := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem erased {p : Program} (clock : Timed start now late) (ready : Starts p.kind s) :
    poll p start now p.kind.beforePoll = poll p start now s := by
  rw [first p clock ready.unanswered,poll,over_iff.mpr clock,(earliest p.kind).2.1]
  obtain ⟨k,_⟩ := p
  cases late <;> cases k <;> rfl

/-- The return in the deadline arm exits wait, not the Script.
Both installation orders still subscribe the assignment callback. -/
theorem Runs.starting (ok : Runs strict p n) (clock : Timed start now late) :
    poll p start now p.kind.beforePoll = some (if late then .deadline else .later) ∧
    (∃ s, Starts p.kind s ∧ poll p start now p.kind.beforePoll = poll p start now s) ∧
    (late = true → ∀ order xs, Admitted p.kind order xs →
      ∃ s t u, Finished p.kind order xs s t u ∧ u.reply = some p.kind.results ∧
      Stop p start s [] now s .deadline) := by
  obtain ⟨s,armed,firstPoll,_⟩ := ok.boot clock
  have same := erased clock armed
  refine ⟨same.trans firstPoll,⟨s,armed,same⟩,?_⟩
  rintro rfl order xs valid
  obtain ⟨u,v,w,path⟩ := ok.total order xs valid
  exact ⟨u,v,w,path,path.facts.2.2.2.2.2.1,.nil,first p clock path.launch.unanswered,by decide⟩

end JsProof.Test262.AsyncAtomicPoll
