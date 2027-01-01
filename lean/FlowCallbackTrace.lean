import FlowCallbackTick

/-!
An independent Flow derivation with the Test262 event list. The remaining
length is the captured iteration window. An abrupt exit or a short-circuit
result ends the trace without adding observations for the unused suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (exit)
open Objects.ArrayCallback (Ops Progress Control Event nextStep)

inductive Trace (sys : Machine) (m : Module) (l : Loop) :
    Progress → Nat → Nat → World → List Event → Reply → World → Prop where
  | done : Trace sys m l p pos 0 s [] (exit id (l.finish p)) s
  | stop : Position sys m l p pos s ev (exit id c) t → nextStep c = .finish result →
      Trace sys m l p pos (n+1) s [ev] (exit id result) t
  | more : Position sys m l p pos s ev (.ok (.more u)) t →
      Trace sys m l u (pos+1) n t rest result w →
      Trace sys m l p pos (n+1) s (ev :: rest) result w

variable {sys : Machine} {s t : World} {m : Module} {q : Model} {ops : Ops Slots}
  {l : Loop} {p : Progress} {pos n : Nat} {events : List Event} {out : Reply}

theorem Trace.runs (proof : Trace sys m l p pos n s events out t) :
    Runs sys (l.scan m p pos n) s out t := by
  induction proof with
  | @done p =>
    rw [Loop.scan_zero]
    cases l.finish p <;> exact .done
  | @stop _ _ _ _ c _ _ _ step final =>
    rw [Loop.scan_succ,Act.bind]
    apply step.runs.bind
    cases c with
    | normal control => cases control <;> cases final; exact .done
    | _ => cases final; exact .done
  | more step _ ih =>
    rw [Loop.scan_succ]
    exact step.runs.thenDo ih

theorem Supports.trace (ok : Supports sys s m q.ops) {h : Heap}
    {trail : Objects.ArrayCallback.Trail Slots}
    (visits : Objects.ArrayCallback.Visits q h p pos trail)
    (window : pos + n = q.length) :
    Trace sys m (view q) p pos n {s with heap := h} trail.events
      (exit id trail.result) {s with heap := trail.heap} := by
  induction visits generalizing n with
  | @done pos _ p past =>
    cases n with
    | zero =>
      have same : (view q).finish p = q.finish p := rfl
      dsimp only
      rw [← same]
      exact .done
    | succ n =>
      rw [← window] at past
      exact False.elim (past (Nat.lt_succ_of_le (Nat.le_add_right _ _)))
  | stop valid tick final =>
    cases n with
    | zero => exact False.elim ((Nat.ne_of_lt valid) window)
    | succ _ => exact .stop (ok.position tick) final
  | @more _ _ _ step u _ valid tick next _ ih =>
    cases n with
    | zero => exact False.elim ((Nat.ne_of_lt valid) window)
    | succ n =>
      have move : exit id step.result = .ok (.more u) := by
        cases result : step.result with
        | normal ctrl => rw [result] at next; cases ctrl <;> cases next; rfl
        | _ => rw [result] at next; cases next
      have first := ok.position tick
      rw [move] at first
      exact .more first (ih (by rw [Nat.succ_add]; exact window))

inductive Replay (sys : Machine) (m : Module) (r : Input) :
    World → List Event → Reply → World → Prop where
  | failed : Runs sys (prepare m r) initial (.error err) next → Replay sys m r initial [] (.error err) next
  | started : Runs sys (prepare m r) initial (.ok loop) next →
      Trace sys m loop loop.start 0 loop.length next log result w →
      Replay sys m r initial log result w

theorem Replay.runs {r : Input} (proof : Replay sys m r s events out t) :
    Runs sys (Act.bind (prepare m r) fun a => a.run m) s out t := by
  cases proof with
  | failed first => exact first.bind .done
  | started first steps => exact first.thenDo steps.runs

theorem Supports.replay (ok : Supports sys s m ops) {h : Heap} {r : Input}
    {trail : Objects.ArrayCallback.Trail Slots}
    (ref : Objects.ArrayCallback.Executes ops h r trail) :
    Replay sys m r {s with heap := h} trail.events
      (exit id trail.result) {s with heap := trail.heap} := by
  cases ref with
  | typeError failed => exact .failed (ok.prepare _ _ _ _ failed)
  | thrown failed => exact .failed (ok.prepare _ _ _ _ failed)
  | @ready _ a _ ready visits =>
    have same : Supports sys s m a.ops := by rw [prepared_ops ready]; exact ok
    refine .started (ok.prepare _ _ _ _ ready) ?_
    exact same.trace visits (Nat.zero_add _)

/-- A completed Test262 callback run is an execution of the function
machine with the same trace, result and post-state. This statement does
not assume successful evaluation by the function machine. -/
theorem agreement {m : Module} {s : World} {operationFuel traceFuel : Nat}
    {method : Objects.ArrayCallback.Method} {v : Val} {args : List Val}
    {trail : Objects.ArrayCallback.Trail Slots}
    (ref : Objects.ArrayCallback.run (opsFor m s operationFuel) s.heap
      (request method v args) traceFuel = some trail) :
    Replay (system m) m (request method v args) s trail.events (exit id trail.result)
      {s with heap := trail.heap} ∧
    Runs (system m) (execute m method v args) s (exit id trail.result) {s with heap := trail.heap} ∧
    ∀ result after, Runs (system m) (execute m method v args) s result after →
      result = exit id trail.result ∧ after = {s with heap := trail.heap} := by
  have history := (implements m s operationFuel).replay (Objects.ArrayCallback.run_iff.mp ref).1
  exact ⟨history,history.runs,fun _ _ ran => ran.deterministic history.runs⟩

end JsProof.Flow.Callback
