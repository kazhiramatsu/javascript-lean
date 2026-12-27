import Test262AsyncForWriteDelta

/-!
Filter the real FIFO history to the two jobs that can change the user
state. A completed observer has exactly one preceding assignment. The
post-state is retained throughout all intervening jobs.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Reactions
open Destructuring (State)
open AsyncForBinding (fault)
open Async (bind_some)

variable {strict helpers : Bool} {p : Program} {s t : World} {j : Job}
  {x : Input} {history : List Job} {d final : State} {r : Exit}
  {a b : AsyncGen.World}

theorem Assigned.counted (h : Assigned strict helpers p x a b (.ok ()) d) :
    Destructuring.global d "iterCount" = some (.num (a.count+1)) ∧
    { a.push .resume with count := a.count+1 }.pull = some b := by
  have scheduled := h.scheduled
  rw [advance] at scheduled
  obtain ⟨_,count,next⟩ := bind_some scheduled
  exact ⟨guard_true count,next⟩

theorem Assigned.rejected {e} (h : Assigned strict helpers p x a b (.error e) d) :
    ∃ why, fault e = some why ∧ (a.push .resume).closeArray (some why) = some b ∧
      b.phase = .closing ∧ b.requests = a.requests ∧ b.count = a.count ∧
      b.tasks.queue = a.tasks.queue ++ [(.closed a.nextObject (some why),
        .fulfilled (.object a.nextObject))] ∧
      b.trace = a.trace ++ [.resume,.close (some why)] := by
  have scheduled := h.scheduled
  rw [advance] at scheduled
  obtain ⟨why,kind,job⟩ := bind_some scheduled
  have direct : (a.push .resume).stream = .direct := h.direct.2
  rw [AsyncGen.World.close,direct] at job
  obtain ⟨c,issued,phase,requests,count,queue,trace⟩ :=
    AsyncGen.close_await (a.push .resume) (some why)
  cases job.symm.trans issued
  exact ⟨why,kind,job,phase,requests,count,queue,
    trace.trans (List.append_assoc _ _ _)⟩

theorem Assigned.segment (h : Assigned strict helpers p x a b r d) :
    AsyncGen.Segment 0 a b := by
  have first := AsyncGen.Segment.push a .resume rfl rfl
  cases r with
  | error =>
    obtain ⟨_,_,scheduled,_⟩ := h.rejected
    exact first.trans (AsyncGen.Segment.closeArray scheduled)
  | ok u =>
    cases u
    exact first.trans (AsyncGen.Block.counted (AsyncGen.Segment.pull h.counted.2))

theorem Listener.segment {client : Listener} {dest : Nat} {result : Async.Outcome}
    (h : client.notify a dest result = some b) : AsyncGen.Segment 0 a b := by
  cases client <;> cases result <;> dsimp only [Listener.notify] at h
  all_goals first | exact AsyncGen.Segment.settle h | exact AsyncGen.Segment.fromObserve h

theorem Inspected.segment (h : Inspected p x a b r d final) : AsyncGen.Segment 0 a b := by
  obtain ⟨_,_,_,_,host⟩ := h.reaction
  exact (AsyncGen.Segment.push a .inspect rfl rfl).trans (Listener.segment host)

theorem Delta.segment (h : Delta strict helpers p s j t) :
    AsyncGen.Segment 0 s.core t.core := by
  cases h with
  | quiet _ _ _ step => exact step
  | wrote _ _ _ _ action => exact action.segment
  | saw _ _ _ _ observer => exact observer.segment

def Proven (strict helpers : Bool) (p : Program) (x : Input) (s : World) : Prop :=
  s.start = x ∧ match s.stage with
    | .waiting => True
    | .written r d => ∃ a b, Assigned strict helpers p x a b r d
    | .observed r d final => (∃ a b, Assigned strict helpers p x a b r d) ∧
        ∃ c e, Inspected p x c e r d final

theorem Delta.progress (h : Delta strict helpers p s j t)
    (before : Proven strict helpers p x s) : Proven strict helpers p x t := by
  obtain ⟨eq,values⟩ := before
  refine ⟨h.input.trans eq,?_⟩
  cases h with
  | quiet _ _ stage => rw [stage]; exact values
  | wrote _ _ _ stage write =>
    rw [stage]
    rw [eq] at write
    exact ⟨_,_,write⟩
  | saw _ start _ stage check =>
    rw [stage]
    rw [start] at values
    rw [eq] at check
    exact ⟨values,_,_,check⟩

theorem stages (run : Runs (engine strict helpers p) s history t) :
    t.stage.marks = s.stage.marks ++ history.filterMap mark := by
  induction run with
  | idle => exact (List.append_nil _).symm
  | @next w v t job queue rest q h tail ih =>
    have order : v.stage.marks = w.stage.marks ++ (mark job).toList :=
      (handled (s := pop w) (j := job) h).order
    rw [ih,order,List.append_assoc,List.filterMap_cons]
    cases mark job <;> rfl

structure Ordered (strict helpers : Bool) (p : Program) (x : Input) (history : List Job)
    (r : Exit) (d final : State) : Prop where
  order : history.filterMap mark = [.write,.inspect]
  write : ∃ a b, Assigned strict helpers p x a b r d
  observed : ∃ c e, Inspected p x c e r d final

theorem ordered (run : Runs (engine strict helpers p) s history t)
    (start : s.stage = .waiting) (finish : t.stage = .observed r d final) :
    Ordered strict helpers p s.start history r d final := by
  have inv : Proven strict helpers p s.start t := by
    apply run.post (Proven strict helpers p s.start)
    · exact ⟨rfl,by rw [start]; trivial⟩
    · intro w v job js _prev _head effect
      exact (handled (s := pop w) (j := job) effect).progress _prev
    · exact fun _ ok _ => ok
  obtain ⟨_,finalStep⟩ := inv
  rw [finish] at finalStep
  have eq := stages run
  rw [start,finish] at eq
  exact ⟨eq.symm,finalStep.1,finalStep.2⟩

end JsProof.Test262.AsyncForWrite
