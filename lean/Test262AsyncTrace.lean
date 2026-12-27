import Test262Reaction
import Test262Async
import Test262AsyncGen

/-!
The Promise script and for-await profiles use the same kind of queue. The
observation of the individual jobs refines each original execution relation.
Fuel counts job removals, including resumptions of an abrupt completion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPost
open Reactions

def scriptJobs : Engine Async.Runtime (Async.Job Async.Reaction) :=
  ⟨fun s => s.promises.queue, Async.Runtime.dropHead, Async.runJob⟩

def loopJobs (p : AsyncGen.Program) : Engine AsyncGen.World (Async.Job AsyncGen.Tag) :=
  ⟨fun s => s.tasks.queue, fun s =>
    { s with tasks := { s.tasks with queue := s.tasks.queue.tail } }, AsyncGen.handle p⟩

theorem script_run (s : Async.Runtime) (n : Nat) :
    scriptJobs.run s n = Async.drain s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases q : s.promises.queue with
    | nil =>
      rw [Engine.idle (eng := scriptJobs) (s := s) q,Async.drain_idle q]
    | cons j js =>
      rw [Engine.next (eng := scriptJobs) (s := s) q,Async.drain_next q]
      change (Async.runJob s.dropHead j >>= _) = _
      cases Async.runJob s.dropHead j with
      | none => rfl
      | some r => exact ih r

theorem loop_pop (p : AsyncGen.Program) {s : AsyncGen.World} {j js}
    (q : s.tasks.queue = j :: js) :
    (loopJobs p).pop s = { s with tasks := { s.tasks with queue := js } } := by
  change { s with tasks := { s.tasks with queue := s.tasks.queue.tail } } = _
  rw [q]
  rfl

theorem loop_run (p : AsyncGen.Program) (s : AsyncGen.World) (n : Nat) :
    (loopJobs p).run s n = AsyncGen.drain p s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases q : s.tasks.queue with
    | nil =>
      rw [Engine.idle (eng := loopJobs p) (s := s) q,AsyncGen.drain_idle p q]
    | cons j js =>
      rw [Engine.next (eng := loopJobs p) (s := s) q,loop_pop p q,AsyncGen.drain_next p q]
      let t := { s with tasks := { s.tasks with queue := js } }
      change (AsyncGen.handle p t j >>= _) = (AsyncGen.handle p t j >>= _)
      cases AsyncGen.handle p t j with
      | none => rfl
      | some r => exact ih r

theorem script_iff {s t : Async.Runtime} :
    Async.Quiesces s t ↔ ∃ history, Runs scriptJobs s history t := by
  constructor
  · intro h
    obtain ⟨n,rep⟩ := h.replay
    have eq := rep 0
    rw [← script_run] at eq
    obtain ⟨jobs,r,_⟩ := Engine.sound eq
    exact ⟨jobs,r⟩
  · rintro ⟨jobs,r⟩
    have eq := r.replay 0
    rw [script_run] at eq
    exact Async.drain_sound eq

theorem loop_iff {p : AsyncGen.Program} {s t : AsyncGen.World} :
    AsyncGen.Quiesces p s t ↔ ∃ history, Runs (loopJobs p) s history t := by
  constructor
  · intro h
    obtain ⟨n,rep⟩ := h.replay
    have eq := rep 0
    rw [← loop_run] at eq
    obtain ⟨jobs,r,_⟩ := Engine.sound eq
    exact ⟨jobs,r⟩
  · rintro ⟨jobs,r⟩
    have eq := r.replay 0
    rw [loop_run] at eq
    exact AsyncGen.drain_sound eq

-- No job inserted by a handler can overtake any job that was already
-- waiting. This states a constraint on the complete history, including
-- jobs scheduled by earlier callbacks in that history.
def Enqueues {S J : Type} (e : Engine S J) : Prop :=
  ∀ w v j js, e.queue w = j :: js →
    e.handle (e.pop w) j = some v → ∃ extra, e.queue v = js ++ extra

theorem fifo {S J : Type} {e : Engine S J} {s t : S} {history : List J}
    (enqueues : Enqueues e) (r : Runs e s history t) :
    ∃ newJobs, history = e.queue s ++ newJobs := by
  induction r with
  | idle q => exact ⟨[],by rw [q]; rfl⟩
  | next q job _ ih =>
    obtain ⟨added,eq⟩ := enqueues _ _ _ _ q job
    obtain ⟨rest,h⟩ := ih
    refine ⟨added ++ rest,?_⟩
    rw [q,h,eq,List.append_assoc]
    rfl

theorem script_budget {p : Async.Program} {m : Async.Main} {s t : Async.Runtime}
    {history : List (Async.Job Async.Reaction)}
    (init : Async.scriptRun {} p.statements = some (m,s))
    (r : Runs scriptJobs s history t) (n : Nat) :
    (p.run n = some (m,t)) ↔ history.length ≤ n := by
  unfold Async.Program.run
  rw [init]
  change (Async.drain s n >>= fun v => some (m,v)) = _ ↔ _
  rw [← script_run]
  constructor
  · intro h
    cases out : scriptJobs.run s n with
    | none => rw [out] at h; cases h
    | some v => exact (r.budget n).mp ⟨v,out⟩
  · intro le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [r.replay]
    rfl

theorem loop_budget {p : AsyncGen.Program} {s t : AsyncGen.World}
    {history : List (Async.Job AsyncGen.Tag)}
    (init : AsyncGen.launch p = some s)
    (r : Runs (loopJobs p) s history t) (n : Nat) :
    p.run n = some t ↔ history.length ≤ n := by
  unfold AsyncGen.Program.run
  rw [init]
  change AsyncGen.drain p s n = some t ↔ _
  rw [← loop_run]
  constructor
  · intro h
    exact (r.budget n).mp ⟨t,h⟩
  · intro le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact r.replay k

end JsProof.Test262.AsyncPost
