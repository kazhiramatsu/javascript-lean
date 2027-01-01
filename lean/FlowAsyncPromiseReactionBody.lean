import FlowShortSeries
import FlowLinearStore
import Test262AsyncPromiseReactionQueue

/-!
The reaction callback updates its log one event at a time. A failed
assertion records the failure before allocating the thrown error.
The guard form instead reports a diagnostic and returns normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


abbrev Step := Code Core (Option Outcome)

def note (e : Event) (result : Option Outcome := none) : Step :=
  .read fun s => .write (s.note e) (.done result)

def fail (testError : Bool) : Step :=
  .read fun s =>
    let id := s.trace.length + 2
    let v := if testError then Async.Value.testError id else .object id
    note (.raise v) (some (.rejected v))

def command (cfg : Config) (f : Frame) : Effect → Step
  | .push x => .read fun s => note (.push (evaluate cfg (view s.trace) f x))
  | .inc cell => note (.increment cell)
  | .append text => note (.append text)
  | .report x => .read fun s => note (.report (evaluate cfg (view s.trace) f x))
  | .guardTest probe failure => .read fun s =>
    if test cfg (view s.trace) f probe then note (.check true)
    else note (.diagnostic failure.message
      (failure.detail.map (evaluate cfg (view s.trace) f))) (some Async.unitResult)
  | .assertion probe => .read fun s =>
    if test cfg (view s.trace) f probe then note (.check true)
    else .write (s.note (.check false)) (fail true)
  | .raise b => fail b

theorem command_eq (cfg : Config) (f : Frame) (s : Core) (x : Effect) :
    effect (command cfg f x) s = some (AsyncPromiseReaction.effect cfg f s x) := by
  cases x with
  | guardTest probe | assertion probe =>
    rw [command,effect,AsyncPromiseReaction.effect]
    cases test cfg (view s.trace) f probe <;> rfl
  | _ => rfl

def callback (cfg : Config) (f : Frame) := finish (command cfg f) Async.unitResult

theorem callback_eq (cfg : Config) (f : Frame) (xs : List Effect) (s : Core) :
    effect (callback cfg f xs) s = some (body cfg f s xs) := by
  unfold callback
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.ShortSeries.next,command_eq,body]
    cases AsyncPromiseReaction.effect cfg f s x with
    | mk stop t =>
      cases stop with
      | none => exact ih t
      | some => rfl

theorem increment_throw (cfg : Config) (s : Core) (f : Frame) (cell : Counter)
    (rest : List Effect) :
    let w := s.note (.increment cell)
    let err := Async.Value.object (w.trace.length+2)
    Flow.VM.Trace expansion (Flow.VM.start (callback cfg f (.inc cell :: .raise false :: rest)) s)
      (Flow.VM.start (.done (.rejected err)) (w.note (.raise err))) := by
  rw [Flow.Linear.trace_iff,callback_eq,increment_then_throw]

theorem early {cfg : Config} {f : Frame} {before after : List Effect} {s t : Core} {r : Outcome}
    (stops : Flow.Runs Flow.Linear.machine (compile (command cfg f) before) s (some r) t) :
    Flow.Runs Flow.Linear.machine (callback cfg f (before ++ after)) s r t :=
  Flow.Runs.bind_iff.mpr ⟨some r,t,Flow.ShortSeries.append.mpr (.inl ⟨r,rfl,stops⟩),.done⟩

end JsProof.Test262.AsyncPromiseReactionComposition
