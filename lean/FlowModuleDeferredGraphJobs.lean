import FlowModuleDeferredGraphReaction
import FlowLinearJobs

/-!
Record every Promise job run during dependency initialization. The
source drain counter includes one final inspection of the empty queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDeferredGraphComposition
open ModuleDeferredGraph (World Task Edge Parent Promises Reaction awaited ended quiet)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

abbrev Job := Reaction × Async.Outcome

def pop (w : World) : World :=
  {w with promises := {w.promises with queue := w.promises.queue.tail}}

def fifo : Reactions.Engine World Job :=
  ⟨fun w => w.promises.queue,pop,fun w j => ModuleDeferredGraph.advance w j.1 j.2⟩

def processor : LinearJobs.Processor World Job where
  fifo := fifo
  handle j := advance j.1 j.2
  job j s t := by
    rw [advance_eq]
    change Option.map _ (ModuleDeferredGraph.advance s j.1 j.2) =
      some ((),t) ↔ ModuleDeferredGraph.advance s j.1 j.2 = some t
    cases ModuleDeferredGraph.advance _ _ _ <;> constructor <;> intro h <;> cases h <;> rfl

def Drained (s : World) (jobs : List Job) (t : World) :=
  LinearJobs.Trace processor (.done ()) quiet s s jobs t

variable {s t : World} {jobs : List Job}

theorem drained_iff :
    Drained s jobs t ↔ Reactions.Runs fifo s jobs t ∧ quiet t = true :=
  LinearJobs.trace_iff.trans (and_iff_right rfl)

theorem drains_iff : (∃ js, Drained s js t) ↔ ModuleDeferredGraph.Drains s t := by
  constructor
  · rintro ⟨js,h⟩
    obtain ⟨run,idle⟩ := drained_iff.mp h
    clear h
    induction run with
    | idle empty => exact .stopped empty idle
    | @next s t u j tail history head step _ ih =>
      obtain ⟨k,v⟩ := j
      change s.promises.queue = (k,v)::tail at head
      change ModuleDeferredGraph.advance (pop s) k v = some t at step
      rw [pop,head,List.tail_cons] at step
      exact .next head step (ih idle)
  · intro h
    have idle := h.completed
    induction h with
    | stopped empty ready => exact ⟨[],drained_iff.mpr ⟨.idle empty,ready⟩⟩
    | @next k v tail s t u head step _ ih =>
      obtain ⟨js,run⟩ := ih idle
      refine ⟨(k,v)::js,drained_iff.mpr ⟨Reactions.Runs.next (js := tail)
        head ?_ (drained_iff.mp run).1,idle⟩⟩
      change ModuleDeferredGraph.advance (pop s) k v = some t
      rw [pop,head,List.tail_cons]
      exact step

theorem budget (run : Drained s jobs t) (n : Nat) :
    ModuleDeferredGraph.drain n s = some t ↔ jobs.length < n := by
  obtain ⟨steps,idle⟩ := drained_iff.mp run
  clear run
  induction steps generalizing n with
  | @idle w empty =>
    cases n with
    | zero => constructor <;> intro h <;> cases h
    | succ n =>
      change w.promises.queue = [] at empty
      rw [ModuleDeferredGraph.drain,empty]
      dsimp only
      rw [idle]
      exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => rfl⟩
  | @next s t u j tail history head step _ ih =>
    cases n with
    | zero => constructor <;> intro h <;> cases h
    | succ n =>
      obtain ⟨k,v⟩ := j
      change s.promises.queue = (k,v)::tail at head
      change ModuleDeferredGraph.advance (pop s) k v = some t at step
      rw [pop,head,List.tail_cons] at step
      rw [ModuleDeferredGraph.drain,head]
      dsimp only
      rw [step,List.length_cons,Nat.succ_lt_succ_iff]
      exact ih n idle

end JsProof.Test262.ModuleDeferredGraphComposition
