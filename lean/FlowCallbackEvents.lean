import FlowCallbackAgreement

/-! A Flow replay fixes the callback event list, even when two different
operation and iteration budgets succeed. An event with a callback always
comes with a real invocation in the state after the property read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (exit)
open Objects.ArrayCallback (Control Event Progress Method nextStep)

variable {sys : Machine} {m : Module} {s t u : World} {l : Loop}
  {p : Progress} {pos n : Nat} {a b : Event} {r v : Exit Control}
  {events other : List Event} {out result : Reply}

theorem Position.unique (left : Position sys m l p pos s a r t)
    (right : Position sys m l p pos s b v u) : a = b ∧ r = v ∧ t = u := by
  obtain ⟨_,read,_⟩ := left.steps
  obtain ⟨_,read',_⟩ := right.steps
  have index := left.index.trans right.index.symm
  rw [index] at read
  have slot := Back.injective (read.deterministic read').1
  have f := left.plan
  rw [index,slot,← right.plan] at f
  refine ⟨?_,left.runs.deterministic right.runs⟩
  cases a; cases b
  cases index; cases slot; cases f; rfl

theorem Position.called {f : Objects.ArrayCallback.Invocation}
    (step : Position sys m l p pos s a r t) (called : a.call = some f) :
    ∃ before answer after, Runs sys (l.probe m a.index) s (exit id a.slot) before ∧
      Runs sys (invoke f) before answer after := by
  obtain ⟨before,read,ran⟩ := step.steps
  rw [step.plan] at called
  cases found : a.slot with
  | normal value =>
    rw [found] at called ran
    cases value with
    | none => cases called
    | some x =>
      change l.callFor p a.index x = some f at called
      change Runs _ (l.present p a.index x) _ _ _ at ran
      rw [Loop.present,Algorithm.present,called] at ran
      obtain ⟨answer,after,hit,_⟩ := Runs.bind_iff.mp ran
      rw [found] at read
      exact ⟨_,_,_,read,hit⟩
  | _ => rw [found] at called; cases called

theorem Trace.unique (left : Trace sys m l p pos n s events out t)
    (right : Trace sys m l p pos n s other result u) : events = other := by
  induction left generalizing other result u with
  | done => cases right; rfl
  | @stop _ _ _ _ c _ _ _ step finish =>
    cases right with
    | stop step' _ => rw [(step.unique step').1]
    | @more _ _ _ _ progress _ _ _ _ _ step' _ =>
      have same := Back.injective (v := .normal (Control.more progress)) (step.unique step').2.1
      rw [same] at finish
      cases finish
  | @more _ _ _ _ progress _ _ _ _ _ step _ ih =>
    cases right with
    | stop step' finish =>
      have same := Back.injective (u := .normal (Control.more progress)) (step.unique step').2.1
      rw [← same] at finish
      cases finish
    | more step' tail =>
      obtain ⟨rfl,eq,rfl⟩ := step.unique step'
      cases eq
      rw [ih tail]

theorem Replay.unique {input : Input} (left : Replay sys m input s events out t)
    (right : Replay sys m input s other result u) : events = other := by
  cases left with
  | failed a =>
    cases right with
    | failed => rfl
    | started b => cases (a.deterministic b).1
  | started a xs =>
    cases right with
    | failed b => cases (a.deterministic b).1
    | started b ys =>
      obtain ⟨eq,rfl⟩ := a.deterministic b
      cases eq
      exact xs.unique ys

theorem same_trail {method : Method} {receiver : Val} {args : List Val}
    {f g i j : Nat} {a b : Objects.ArrayCallback.Trail Slots}
    (left : Objects.ArrayCallback.run (opsFor m s f) s.heap (request method receiver args) i = some a)
    (right : Objects.ArrayCallback.run (opsFor m s g) s.heap (request method receiver args) j = some b) :
    a = b := by
  have events := (agreement left).1.unique (agreement right).1
  obtain ⟨res,t⟩ := (agreement left).2.1.deterministic (agreement right).2.1
  have same := Back.injective res
  have heap : a.heap = b.heap := congrArg World.heap t
  cases a; cases b
  cases events; cases same; cases heap; rfl

end JsProof.Flow.Callback
