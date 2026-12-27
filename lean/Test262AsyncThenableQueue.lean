import Test262AsyncThenableObserve

/-!
Native FIFO jobs plus an immutable receiver and callback registry.
Only our two reserved marker shapes are recognized. All other callbacks
fail closed. Reactions.Engine.run accepts a budget only if the queue has
actually emptied. The host then checks all result promises, original
object identity, source expectations and the single successful report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open PromiseMethod (Job Pair)
open Async (Outcome bind_some)

def react (f : File) (s : State) (cap : Pair) (r : Outcome) : Callback → Option State
  | .element i => element f s i cap r
  | .inspect => inspect f s cap r
  | .report => report s cap r
  | .delayed captured code => do
    guard (r == Async.unitResult)
    resume s captured cap code

inductive Work where
  | dispatch (id : Nat) (receiver : Async.Value) (body : Body)
  | reaction (cap : Pair) (r : Outcome) (cb : Callback)
  deriving Repr

def decode (f : File) (s : State) : Job → Option Work
  | (.assimilate id receiver (.custom []),.fulfilled (.scalar .undef)) => do
    return .dispatch id receiver (← f.body receiver)
  | (.reaction cap (.thenPair (.callback []) (.callback [])),r) => do
    return .reaction cap r (← PromiseMethod.lookup cap s.callbacks)
  | _ => none

def perform (f : File) (s : State) : Work → Option State
  | .dispatch id receiver body => enter (s.dispatch id receiver) (s.world.pair id) body
  | .reaction cap r step => react f s cap r step

def handle (f : File) (s : State) (j : Job) : Option State := do
  perform f s (← decode f s j)

def pop (s : State) := s.replace (PromiseMethod.pop s.world)

def File.engine (f : File) : Reactions.Engine State Job :=
  ⟨fun s => s.world.tasks.queue,pop,handle f⟩

def File.limit (f : File) : Nat :=
  f.inputs.length * (2 * f.declarations.length + 1) + 2

def File.run (f : File) : Option State := do
  f.engine.run (← f.start) f.limit

def File.Execution (f : File) (last : State) : Prop :=
  ∃ first history, f.start = some first ∧ Reactions.Runs f.engine first history last ∧
    history.length ≤ f.limit

theorem File.run_iff (f : File) (last : State) : f.run = some last ↔ f.Execution last := by
  unfold run Execution
  constructor
  · intro ok
    obtain ⟨first,started,steps⟩ := bind_some ok
    obtain ⟨history,ran,n⟩ := Reactions.Engine.sound steps
    exact ⟨first,history,started,ran,n⟩
  · rintro ⟨first,history,started,ran,n⟩
    obtain ⟨extra,len⟩ := Nat.exists_eq_add_of_le n
    rw [started,len]
    exact ran.replay extra

theorem File.Execution.unique {f : File} {a b : State}
    (x : f.Execution a) (y : f.Execution b) : a = b :=
  Option.some.inj (((f.run_iff _).mpr x).symm.trans ((f.run_iff _).mpr y))

def State.quiet (s : State) : Bool :=
  s.world.tasks.queue.isEmpty && s.world.tasks.unhandled.isEmpty &&
    (List.range s.world.tasks.fresh).all fun i =>
      match s.world.tasks.lookup i with
      | some (.settled _) => true
      | _ => false

def matchesNow (f : File) (s : State) (o : Sample) : Bool :=
  f.decide o == some .verified && o.value.isRejection == f.client.rejection &&
    match s.world.tasks.lookup aggregateCap.dest with
    | some (.settled r) => r == o.value
    | _ => false

def File.complete (f : File) (s : State) : Bool :=
  s.quiet && s.world.host.checks && s.world.host.reports == [Async.undef] &&
    s.rows.length == f.inputs.length && s.sample.any (matchesNow f s)

def File.Success (f : File) (s : State) : Prop := f.Execution s ∧ f.complete s = true

def File.check (f : File) := f.run.any f.complete

theorem File.check_iff (f : File) : f.check = true ↔ ∃ s, f.Success s := by
  unfold check
  constructor
  · intro valid
    cases run : f.run with
    | none => rw [run] at valid; cases valid
    | some last =>
      rw [run] at valid
      exact ⟨last,(f.run_iff _).mp run,valid⟩
  · rintro ⟨last,ran,done⟩
    rw [(f.run_iff _).mpr ran]
    exact done

end JsProof.Test262.AsyncThenable
