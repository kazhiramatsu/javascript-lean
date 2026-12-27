import Test262AsyncPromiseFinallySegment

/-!
A profile execution is a finite FIFO history draining to quiescence. A cut before an observer is an actual execution boundary in that same history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (Pair Job)
open Async (bind_some)

def File.run (f : File) : Option State := do
  let first ← f.launch
  f.engine.run first 8

def File.Execution (f : File) (last : State) : Prop :=
  ∃ s jobs, f.launch = some s ∧ Reactions.Runs f.engine s jobs last ∧ jobs.length ≤ 8

theorem File.run_iff (f : File) (last : State) : f.run = some last ↔ f.Execution last := by
  unfold run
  constructor
  · intro h
    obtain ⟨s,launch,h⟩ := bind_some h
    obtain ⟨jobs,steps,len⟩ := Reactions.Engine.sound h
    exact ⟨s,jobs,launch,steps,len⟩
  · rintro ⟨s,jobs,launch,steps,len⟩
    rw [launch]
    change f.engine.run s 8 = _
    obtain ⟨extra,total⟩ := Nat.exists_eq_add_of_le len
    rw [total,steps.replay extra]

variable {f : File} {s t last : State} {jobs : List Job}

theorem File.Execution.unique (x : f.Execution last) (y : f.Execution t) : last = t :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

def advance (f : File) (s : State) : Nat → Option State
  | 0 => some s
  | n+1 => do advance f (← f.engine.step s) n

theorem advance_suffix (run : Reactions.Runs f.engine s jobs last) {n : Nat}
    (steps : advance f s n = some t) :
    ∃ before after, jobs = before ++ after ∧ before.length = n ∧
      Reactions.Runs f.engine t after last := by
  induction n generalizing s jobs with
  | zero =>
    cases steps
    exact ⟨[],_,rfl,rfl,run⟩
  | succ n ih =>
    rw [advance,Reactions.Engine.step] at steps
    cases run with
    | idle q => rw [q] at steps; cases steps
    | @next _ u _ j _ rest q done suffix =>
      rw [q] at steps
      change (f.engine.handle (f.engine.pop _) j >>= _) = _ at steps
      rw [done] at steps
      obtain ⟨before,after,eq,len,r⟩ := ih suffix steps
      exact ⟨j::before,after,by rw [eq]; rfl,by rw [List.length_cons,len],r⟩

def File.pause (f : File) (n : Nat) : Option State := do advance f (← f.launch) n

theorem File.Execution.boundary (run : f.Execution last) {n : Nat}
    (cut : f.pause n = some t) {job : Job} (q : t.world.tasks.queue = [job]) :
    ∃ s before after, f.launch = some s ∧ before.length = n ∧
      Reactions.Runs f.engine s (before ++ job :: after) last ∧
      Reactions.Runs f.engine t (job :: after) last := by
  obtain ⟨s,jobs,launch,steps,_⟩ := run
  unfold File.pause at cut
  rw [launch] at cut
  obtain ⟨before,rest,order,len,suffix⟩ := advance_suffix steps cut
  rw [order] at steps
  change f.engine.queue t = [job] at q
  cases suffix with
  | idle same => rw [q] at same; cases same
  | next same done tail =>
    rw [q] at same
    cases same
    exact ⟨s,before,_,launch,len,steps,.next q done tail⟩

end JsProof.Test262.AsyncPromiseFinally
