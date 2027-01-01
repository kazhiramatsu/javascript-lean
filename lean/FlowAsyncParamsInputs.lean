import FlowAsyncParamsState

/-! Select the actual method from the projected object layout and
    evaluate every argument in the outer environment. Invalid reads
    here do not count as a fault in a parameter initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

variable {p : AsyncParams.Program} {s t : Frame} {g : Globals}
  {xs : List Term} {inputs : List Async.Value}

def arguments (g : Globals) : List Term → Code (List Async.Value)
  | [] => .done []
  | x :: rest => .read fun _ =>
    match AsyncParams.eval g [] {} x with
    | .error _ => .blocked "unreadable outer argument"
    | .ok v => (arguments g rest).bind fun vs => .done (v::vs)

theorem arguments_iff :
    Runs machine (arguments g xs) s inputs t ↔
      AsyncParams.arguments g xs = .ok inputs ∧ t = s := by
  induction xs generalizing inputs t with
  | nil =>
    rw [arguments,Runs.done_iff,AsyncParams.arguments,Except.ok.injEq]
    exact and_congr Iff.rfl eq_comm
  | cons x xs ih =>
    rw [arguments,Runs.read_iff,AsyncParams.arguments]
    cases AsyncParams.eval g [] {} x with
    | error =>
      constructor
      · intro bad; cases bad
      · rintro ⟨bad,_⟩; cases bad
    | ok v =>
      constructor
      · intro ran
        obtain ⟨vs,u,tail,done⟩ := Runs.bind_iff.mp ran
        obtain ⟨ok,rfl⟩ := ih.mp tail
        cases done
        rw [ok]
        exact ⟨rfl,rfl⟩
      · rintro ⟨ok,rfl⟩
        cases step : AsyncParams.arguments g xs with
        | error => rw [step] at ok; cases ok
        | ok vs =>
          rw [step] at ok
          cases ok
          exact Runs.bind_iff.mpr ⟨vs,_,ih.mpr ⟨step,rfl⟩,.done⟩

def inputsFor (p : AsyncParams.Program) : Code (List Async.Value) :=
  .read fun _ =>
    match AsyncParams.select p.form p.definition.params with
    | some (.object 4) => arguments p.globals p.args
    | _ => .blocked "expected the function object"

theorem inputs_iff :
    Runs machine (inputsFor p) s inputs t ↔
      AsyncParams.arguments p.globals p.args = .ok inputs ∧ t = s := by
  rw [inputsFor,Runs.read_iff,AsyncParams.selected]
  exact arguments_iff

end JsProof.Test262.AsyncParamsComposition
