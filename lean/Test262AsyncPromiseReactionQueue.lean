import Test262AsyncPromiseReactionExec

/-!
Ordinary calls receive the original outcome. Missing handlers forward it unchanged. A deferred block is a fulfillment handler attached to a fresh Promise.resolve(), with a separate result capability. Every step preserves the full history on both sides of the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Async (Outcome bind_some)

def respond (cfg : Config) (s : Core) (r : Outcome) : Handler → Outcome × Core
  | .absent => (r,s)
  | .done => (Async.unitResult,s.note (.report (PromiseMethod.value r)))
  | .callback code => body cfg (invoke cfg.strict r) s code

def call (cfg : Config) (s : Core) (j : Job) : Option (Outcome × Core) :=
  match j.1.target with
  | .ordinary link => some (respond cfg s j.2 (link.select j.2))
  | .deferred code =>
    if j.2.isRejection then some (j.2,s)
    else proceed (act cfg (invoke cfg.strict j.2)) s code

def push (cfg : Config) (s : World) (j : Job) (r : Outcome) (t : Core) : World :=
  let row := Entry.mk j (activation cfg.strict j) s.core.trace t.trace r
  ⟨t,s.journal ++ [row]⟩

def dispatch (cfg : Config) (s : World) (j : Job) : Option World := do
  let (r,after) ← call cfg s.core j
  let t ← after.settle j.1.dest r
  return push cfg s j r t

def pop (s : World) : World :=
  {s with core := {s.core with tasks := {s.core.tasks with queue := s.core.tasks.queue.tail}}}

def machine (cfg : Config) : Reactions.Engine World Job :=
  ⟨fun s => s.core.tasks.queue,pop,dispatch cfg⟩

def Program.runWith (p : Program) (strict : Bool) (fuel : Nat) : Option World := do
  let (r,core) ← p.launch strict
  guard (decide (r = Async.unitResult))
  (machine (p.config strict)).run ⟨core,[]⟩ fuel

def Program.run (p : Program) (strict : Bool) := p.runWith strict 64

theorem dispatch_iff {cfg : Config} {s t : World} {j : Job} :
    dispatch cfg s j = some t ↔ ∃ input after last, call cfg s.core j = some (input,after) ∧
      after.settle j.1.dest input = some last ∧ t = push cfg s j input last := by
  unfold dispatch
  constructor
  · intro h
    obtain ⟨⟨r,u⟩,called,h⟩ := bind_some h
    obtain ⟨v,done,h⟩ := bind_some h
    cases h
    exact ⟨r,u,v,called,done,rfl⟩
  · rintro ⟨r,u,v,called,done,rfl⟩
    rw [called]
    change (u.settle j.fst.dest r >>= _) = _
    rw [done]
    rfl

theorem missing (cfg : Config) (s : Core) (r : Outcome) :
    respond cfg s r .absent = (r,s) := rfl

theorem identity (cfg : Config) (s : Core) (v : Async.Value) (err : Handler) :
    respond cfg s (.fulfilled v) ((Link.mk .absent err).select (.fulfilled v)) =
      (.fulfilled v,s) := rfl

theorem thrower (cfg : Config) (s : Core) (e : Async.Value) (ok : Handler) :
    respond cfg s (.rejected e) ((Link.mk ok .absent).select (.rejected e)) =
      (.rejected e,s) := rfl

theorem append_then_throw (cfg : Config) (s : Core) (f : Frame)
    (text : Values.Text) (rest : List Effect) :
    let w := s.note (.append text)
    let err := Async.Value.object (w.trace.length+2)
    body cfg f s (.append text :: .raise false :: rest) = (.rejected err,w.note (.raise err)) := rfl

theorem increment_then_throw (cfg : Config) (s : Core) (f : Frame)
    (cell : Counter) (rest : List Effect) :
    let w := s.note (.increment cell)
    let err := Async.Value.object (w.trace.length+2)
    body cfg f s (.inc cell :: .raise false :: rest) = (.rejected err,w.note (.raise err)) := rfl

end JsProof.Test262.AsyncPromiseReaction
