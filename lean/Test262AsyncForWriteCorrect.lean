import Test262AsyncForWriteFrame

/-!
The judgement quantifies over an actual run, independently of the
checker's budget. A successful run can be replayed with precisely any
budget at least the number of jobs in its unique execution history.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Reactions
open AsyncForBinding (fault delivered)
open Async (bind_some)
open Destructuring (State)

def Accepted (p : Program) (s : World) : Prop := s.valid p = true ∧ AsyncGen.Accepted s.core

structure Execution (p : Program) (strict helpers : Bool) (s : World) (jobs : List Job)
    (t : World) : Prop where
  start : launch strict helpers p = some s
  steps : Runs (engine strict helpers p) s jobs t
  accepted : Accepted p t

def Program.Passes (p : Program) (strict helpers : Bool) : Prop :=
  ∃ s jobs t, Execution p strict helpers s jobs t

variable {p : Program} {strict helpers : Bool} {s t u : World} {jobs : List Job}

theorem Program.sound {n : Nat} (h : p.run strict helpers n = some t) :
    ∃ first history, launch strict helpers p = some first ∧ Runs (engine strict helpers p) first history t ∧
      history.length ≤ n := by
  unfold Program.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Program.checked (h : p.check strict helpers = true) : p.Passes strict helpers := by
  unfold Program.check at h
  cases eval : p.run strict helpers 6 with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some,Bool.and_eq_true] at h
    obtain ⟨first,log,start,steps,_⟩ := Program.sound eval
    exact ⟨first,log,t,start,steps,h.1,t.core.verdict_iff.mp (of_decide_eq_true h.2)⟩

theorem Execution.deterministic {first : World} {other : List Job}
    (x : Execution p strict helpers s jobs t) (y : Execution p strict helpers first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (x.start.symm.trans y.start)
  subst first
  exact ⟨rfl,x.steps.deterministic y.steps⟩

theorem Program.refute {n : Nat} (h : p.run strict helpers n = some t)
    (bad : ¬ Accepted p t) : ¬ p.Passes strict helpers := by
  rintro ⟨first,log,last,ok⟩
  obtain ⟨other,history,start,steps,_⟩ := Program.sound h
  have eq := Option.some.inj (start.symm.trans ok.start)
  subst other
  have final := (steps.deterministic ok.steps).2
  subst last
  exact bad ok.accepted

theorem Execution.replay (h : Execution p strict helpers s jobs t) (n : Nat) :
    p.run strict helpers n = some t ↔ jobs.length ≤ n := by
  unfold Program.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem World.result (h : s.valid p = true) :
    ∃ r d final result, s.stage = .observed r d final ∧
      p.observer.listener.matches d r = true ∧
      s.core.tasks.lookup 0 = some (.settled result) ∧
      delivered p.form s.core r result = true := by
  unfold World.valid at h
  cases stage : s.stage <;> rw [stage] at h
  · cases h
  · cases h
  · rename_i r d final
    rw [Bool.and_eq_true] at h
    obtain ⟨agree,response⟩ := h
    unfold World.response at response
    cases stored : s.core.tasks.lookup 0 <;> rw [stored] at response
    · cases response
    · rename_i state
      cases state with
      | pending => cases response
      | settled result => exact ⟨r,d,final,result,rfl,agree,rfl,response⟩

structure Post (p : Program) (strict helpers : Bool) (s : World) (jobs : List Job)
    (t : World) (r : Exit) (d final : State) : Prop where
  execution : Execution p strict helpers s jobs t
  input : Supplied strict helpers p s.start
  order : Ordered strict helpers p s.start jobs r d final
  assignment : Applied strict helpers p s.start r d
  observer : Destructuring.Sequence (Destructuring.Write.observe false)
    (outside p.argumentsSlot s.start.outer d) p.observer.checks final
  retained : Retained (outside p.argumentsSlot s.start.outer d) final p.observer.checks
  satisfies : p.observer.listener.matches d r = true
  result : t.stage = .observed r d final
  reply : ∃ result, t.core.tasks.lookup 0 = some (.settled result) ∧
    delivered p.form t.core r result = true
  queue : ∃ added, jobs = s.core.tasks.queue ++ added ∧ Async.Change s.core.tasks t.core.tasks added
  pulls : AsyncGen.pulls t.core.trace = t.core.count+1
  consumed : t.core.remaining = []
  fetched : AsyncGen.fetched t.core.trace = 1
  notified : Async.GoodEvents t.core.host.trace
  replay : ∀ n, p.run strict helpers n = some t ↔ jobs.length ≤ n

theorem Execution.effects (h : Execution p strict helpers s jobs t) :
    ∃ r d final, Post p strict helpers s jobs t r d final := by
  obtain ⟨valid,ok⟩ := h.accepted
  have init := h.start
  have run := h.steps
  obtain ⟨origin,_,waiting⟩ := launch_at init
  obtain ⟨r,d,final,outcome,finished,agree,saved,sent⟩ := World.result valid
  have history := ordered run waiting finished
  obtain ⟨_,_,written⟩ := history.write
  obtain ⟨_,_,inspected⟩ := history.observed
  obtain ⟨_,_,actual,observed,_⟩ := inspected.reaction
  obtain ⟨seen,retained⟩ := seen_after agree actual observed
  obtain ⟨pulls,empty,one⟩ := fetched_one init run
  exact ⟨r,d,final,h,supplied origin,history,written.assignment,seen,retained,agree,finished,
    ⟨outcome,saved,sent⟩,job_promises run,pulls,empty,one,host_events init run ok,h.replay⟩

theorem Program.postcondition (ok : p.Passes strict helpers) :
    ∃ first history last r d final, Post p strict helpers first history last r d final := by
  obtain ⟨first,history,last,exec⟩ := ok
  exact ⟨first,history,last,exec.effects⟩

variable {r : Exit} {d final : State}

theorem Post.writes (h : Post p strict helpers s jobs t r d final)
    {x : String} (ne : x ≠ "arguments") :
    Destructuring.global final x = Destructuring.global d x := by
  unfold Destructuring.global
  rw [h.retained.globals]
  exact outside_other _ _ _ ne

theorem Post.heap (h : Post p strict helpers s jobs t r d final) :
    final.heap = d.heap :=
  h.retained.heap.trans (outside_heap _ _ _).1

-- A failed PutValue can expose earlier writes. Assignment and the callback
-- use the very same store up to the restoration of the arguments slot.
theorem Post.interrupted (h : Post p strict helpers s jobs t r d final)
    {e : Destructuring.Error} {failure : State}
    (early : (Destructuring.Write.pattern strict p.loop.target s.start.value).run
      s.start.data = some (.error e,failure)) :
    r = .error e ∧ d = failure ∧ final.heap = failure.heap ∧
      ∀ x, x ≠ "arguments" → Destructuring.global final x = Destructuring.global failure x := by
  obtain ⟨err,eq⟩ := h.assignment.first_error early
  subst failure
  exact ⟨err,rfl,h.heap,fun _ ne => h.writes ne⟩

-- A rejection first closes the outer adapter. The constructor of the
-- error sent to close is also the constructor stored on the first promise.
theorem Post.rejected {e : Destructuring.Error}
    (h : Post p strict helpers s jobs t (.error e) d final) :
    ∃ a b kind reason,
      Assigned strict helpers p s.start a b (.error e) d ∧
      fault e = some kind ∧ b.phase = .closing ∧
      b.tasks.queue = a.tasks.queue ++ [(.closed a.nextObject (some kind),
        .fulfilled (.object a.nextObject))] ∧
      t.core.tasks.lookup 0 = some (.settled (.rejected reason)) ∧
      t.core.fault reason = some kind := by
  obtain ⟨a,b,written⟩ := h.order.write
  obtain ⟨kind,known,_,phase,_,_,queue,_⟩ := written.rejected
  obtain ⟨reply,settled,seen⟩ := h.reply
  cases reply with
  | fulfilled => cases seen
  | rejected reason =>
    rw [delivered,known,Bool.and_eq_true] at seen
    exact ⟨a,b,kind,reason,written,known,phase,queue,settled,of_decide_eq_true seen.2⟩

end JsProof.Test262.AsyncForWrite
