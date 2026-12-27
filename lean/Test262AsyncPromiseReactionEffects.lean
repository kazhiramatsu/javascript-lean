import Test262AsyncPromiseReactionQueue

/-!
Setup, nested registration and callbacks append to the existing log. They only allocate, subscribe or settle in the promise table. These statements include failures and callbacks which throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Async (Outcome bind_some)

structure Segment (s t : Core) : Prop where
  localTasks : Async.Local s.tasks t.tasks
  writes : ∃ log, t.trace = s.trace ++ log

variable {s t u : Core} {cfg : Config} {f : Frame} {id : Nat} {r : Outcome}

theorem Segment.refl (s : Core) : Segment s s :=
  ⟨.refl _,[],(List.append_nil _).symm⟩

theorem Segment.trans (a : Segment s t) (b : Segment t u) : Segment s u := by
  obtain ⟨first,aa⟩ := a.writes
  obtain ⟨last,bb⟩ := b.writes
  exact ⟨a.localTasks.trans b.localTasks,first ++ last,by rw [bb,aa,List.append_assoc]⟩

theorem Segment.note (s : Core) (e : Event) : Segment s (s.note e) :=
  ⟨.refl _,[e],rfl⟩

theorem Segment.effect (cfg : Config) (frame : Frame) (s : Core) (op : Effect) :
    Segment s (AsyncPromiseReaction.effect cfg frame s op).2 := by
  cases op with
  | guardTest probe fail =>
    rw [AsyncPromiseReaction.effect]
    cases test cfg (view s.trace) frame probe <;> exact note s _
  | assertion probe =>
    rw [AsyncPromiseReaction.effect]
    cases test cfg (view s.trace) frame probe
    · exact (note s (.check false)).trans (note _ _)
    · exact note s _
  | _ => exact note s _

theorem Segment.body (cfg : Config) (frame : Frame) (s : Core) (code : List Effect) :
    Segment s (AsyncPromiseReaction.body cfg frame s code).2 := by
  induction code generalizing s with
  | nil => exact refl _
  | cons op rest ih =>
    have first := effect cfg frame s op
    rw [AsyncPromiseReaction.body]
    cases step : AsyncPromiseReaction.effect cfg frame s op with
    | mk stop t =>
      rw [step] at first
      cases stop with
      | none => exact first.trans (ih t)
      | some => exact first

theorem Segment.alloc (s : Core) : Segment s s.alloc := ⟨.alloc _,[],(List.append_nil _).symm⟩

theorem Segment.settle (h : s.settle id r = some t) : Segment s t := by
  unfold Core.settle at h
  obtain ⟨tasks,done,h⟩ := bind_some h
  cases h
  exact ⟨.settle done,[.settle id r],rfl⟩

theorem Segment.source {input : Option Outcome} (h : s.source input = some t) : Segment s t := by
  cases input with
  | none => cases h; exact alloc _
  | some r => rw [Core.source] at h; exact (alloc s).trans (settle h)

theorem Segment.sources {inputs : List (Option Outcome)} (h : s.sources inputs = some t) :
    Segment s t := by
  induction inputs generalizing s with
  | nil => cases h; exact refl _
  | cons _ _ ih =>
    rw [Core.sources] at h
    obtain ⟨_,first,h⟩ := bind_some h
    exact (source first).trans (ih h)

theorem Segment.getter (cfg : Config) (s : Core) (id : Nat) :
    Segment s (inspect cfg id s) := by
  unfold inspect
  cases cfg.getter && id == 0
  · exact refl _
  · exact note _ _

theorem Segment.register {target : Target}
    (h : register cfg id target s = some t) : Segment s t := by
  unfold AsyncPromiseReaction.register at h
  obtain ⟨_,listen,h⟩ := bind_some h
  cases h
  refine ((getter cfg s id).trans (alloc _)).trans ?_
  exact ⟨.subscribe listen,[.registered id s.tasks.fresh],rfl⟩

theorem Segment.chain {steps : List Link} (h : chain cfg s id steps = some t) :
    Segment s t := by
  induction steps generalizing s id with
  | nil => cases h; exact refl _
  | cons _ _ ih =>
    rw [AsyncPromiseReaction.chain] at h
    obtain ⟨_,first,h⟩ := bind_some h
    exact (register first).trans (ih h)

theorem Segment.tick {code : List Action} {links : List Link}
    (h : tick cfg s code links = some t) : Segment s t := by
  unfold AsyncPromiseReaction.tick at h
  obtain ⟨_,create,h⟩ := bind_some h
  obtain ⟨_,first,h⟩ := bind_some h
  exact ((source create).trans (register first)).trans (chain h)

theorem advance_iff {step : Option Core} {v : Option Outcome}
    (h : advance step = some (v,t)) : step = some t := by
  unfold advance at h
  obtain ⟨_,exec,h⟩ := bind_some h
  cases h
  exact exec

theorem Segment.act {op : Action} {out : Option Outcome}
    (h : act cfg f s op = some (out,t)) : Segment s t := by
  cases op with
  | effect cmd =>
    rw [AsyncPromiseReaction.act] at h
    have one := effect cfg f s cmd
    rw [Option.some.inj h] at one
    exact one
  | resolve => rw [AsyncPromiseReaction.act] at h; exact settle (advance_iff h)
  | chain => rw [AsyncPromiseReaction.act] at h; exact chain (advance_iff h)

theorem Segment.top {op : Top} {out : Option Outcome}
    (h : top cfg s op = some (out,t)) : Segment s t := by
  cases op with
  | action => rw [AsyncPromiseReaction.top] at h; exact act h
  | later => rw [AsyncPromiseReaction.top] at h; exact tick (advance_iff h)

theorem Segment.proceed {α : Type} {code : List α} {run : Core → α → Option Progress}
    (step : ∀ {s t op out}, run s op = some (out,t) → Segment s t)
    (h : proceed run s code = some (r,t)) : Segment s t := by
  induction code generalizing s with
  | nil => cases h; exact refl _
  | cons _ _ ih =>
    rw [AsyncPromiseReaction.proceed] at h
    obtain ⟨⟨stop,_⟩,first,h⟩ := bind_some h
    cases stop with
    | none => exact (step first).trans (ih h)
    | some => cases h; exact step first

theorem Segment.launch {strict : Bool} {p : Program}
    (h : p.launch strict = some (r,t)) : Segment {} t := by
  unfold Program.launch at h
  obtain ⟨_,initial,h⟩ := bind_some h
  exact (sources initial).trans (proceed top h)

theorem Segment.respond (cfg : Config) (s : Core) (r : Outcome) (handler : Handler) :
    Segment s (AsyncPromiseReaction.respond cfg s r handler).2 := by
  cases handler with
  | absent => exact refl _
  | done => exact note _ _
  | callback code => exact body cfg _ s code

theorem Segment.call {job : Job} (h : call cfg s job = some (r,t)) : Segment s t := by
  unfold AsyncPromiseReaction.call at h
  cases target : job.1.target with
  | ordinary link =>
    rw [target] at h
    have one := respond cfg s job.2 (link.select job.2)
    rw [Option.some.inj h] at one
    exact one
  | deferred code =>
    rw [target] at h
    cases branch : job.2.isRejection <;> rw [branch] at h
    · exact proceed act h
    · cases h; exact refl _

theorem dispatched {w v : World} {j : Job}
    (h : dispatch cfg w j = some v) : Segment w.core v.core := by
  obtain ⟨_,_,_,called,done,rfl⟩ := dispatch_iff.mp h
  exact (Segment.call called).trans (Segment.settle done)

end JsProof.Test262.AsyncPromiseReaction
