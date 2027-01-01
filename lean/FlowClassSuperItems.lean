import FlowClassSuperClosed
import FlowClassSpreadFile
import FlowClassLinearFallback
import Test262SuperBridge

/-! Evaluate each spread against the constructor's actual argument state.
    An abrupt observation is supported and visible to the caller. Only a
    missing interpretation uses the unsupported fallback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.SuperScripts.ItemsFlow
open SpreadScripts (State Slot Setup Goal Cursor Test)
open Flow.Linear (Cell effect sequence)
open Flow.Constructor (Command Models Parent)

variable {env : Setup} {xs : List Slot} {goal : Goal}

def cursor : Cell (ItemStore × Cursor) SpreadScripts.SpreadFlow.World where
  get w := (w.1.state,w.2)
  put w v := ({w.1 with state := v.1},v.2)
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

abbrev Code := Command ItemStore Cursor Failure

def arguments (env : Setup) (xs : List Slot) : Code (List Nat) :=
  Flow.Linear.onBlocked
    ((cursor.embed (SpreadScripts.SpreadFlow.slots env xs)).bind fun _ =>
      .read fun w =>
        match w.1.state.failure with
        | none => .done (.ok w.1.state.items)
        | some e => .done (.error (.argument e)))
    (.done (.error .unsupported))

theorem arguments_model (env xs goal) :
    Models (arguments env xs) (itemCall env xs goal).arguments := by
  intro s c
  rw [arguments,Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,
    sequence,Cell.embedded]
  dsimp only [cursor,itemCall]
  rw [SpreadScripts.SpreadFlow.slots_effect]
  cases SpreadScripts.execute env s.state xs with
  | none => rfl
  | some final =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,
      SpreadScripts.SpreadFlow.finish,effect]
    cases final.failure <;> rfl

def parent : Goal → List Nat → Code Unit
  | .raises _,_ => .done (.ok ())
  | .returns body bump _,args =>
    (cursor.embed (SpreadScripts.SpreadFlow.tests args body)).bind fun passed =>
      if passed then
        .read fun w => .write ({w.1 with count := w.1.count + bump},w.2) (.done (.ok ()))
      else .done (.error .assertion)

theorem parent_model (env xs goal) :
    Parent (itemCall env xs goal) (parent goal) := by
  intro args s c
  cases goal with
  | raises => rfl
  | returns body bump count =>
    rw [parent,sequence,Cell.embedded]
    dsimp only [cursor,itemCall]
    rw [SpreadScripts.SpreadFlow.test_effect]
    cases body.all (Test.observe s.state args) <;> rfl

def compile (env : Setup) (xs : List Slot) (goal : Goal) (n : Nat) :=
  Flow.Constructor.closed (itemCall env xs goal) (arguments env xs) (parent goal) n

def Invocation (env : Setup) (xs : List Slot) (goal : Goal) (n : Nat)
    (out : SuperCall.Receipt (SuperCall.Frame ItemStore) Failure SuperCall.Instance) :=
  Flow.Constructor.Trace (compile env xs goal n) (SuperCall.start {}) ({} : Cursor) out

theorem invocation_iff {n out} : Invocation env xs goal n out ↔
    (itemCall env xs goal).Runs {} n out :=
  Flow.Constructor.closed_iff (arguments_model env xs goal) (parent_model env xs goal)

theorem failed_arguments {final e} (ran : SpreadScripts.Evaluates env {} xs final)
    (bad : final.failure = some e) (n : Nat) :
    Invocation env xs goal n
      (.stopped .arguments (.argument e),SuperCall.start {state := final}) := by
  apply invocation_iff.mpr
  apply SuperCall.Closed.arguments_error
  simp only [itemCall,(SpreadScripts.execute_iff ..).mpr ran,bad]

theorem successful_call {final body bump count}
    (ran : SpreadScripts.Evaluates env {} xs final) (ok : final.failure = none)
    (tests : ∀ t ∈ body, SpreadScripts.Holds final t) (bound : 0 + bump = count) (n : Nat) :
    Invocation env xs (.returns body bump count) n (SuperCall.returned ⟨final,count⟩ n) := by
  apply invocation_iff.mpr
  apply SuperCall.Closed.success (args := final.items) (t := {state := final})
  · simp only [itemCall,(SpreadScripts.execute_iff ..).mpr ran,ok]
  · simp only [itemCall,(SpreadScripts.tests_iff ..).mpr tests,ite_true,bound]

end JsProof.Test262.SuperScripts.ItemsFlow
