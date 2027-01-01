import FlowAsyncParamsBody

/-! A successful generator parameter list suspends the activation
    before the first request. Initialization failure never reaches the
    suspension or body. Nested function calls own fresh parameter slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Stage)
variable {p : AsyncParams.Program} {e : Evaluation} {t : Frame} {stage : Stage}

def scope (e : Evaluation) : Frame := {scope := e.bound.world}

def paused : Stage → Bool
  | .suspended => true
  | _ => false

def returned (e : Evaluation) (stage : Stage) : Frame :=
  {scope := e.bound.world,suspended := paused stage}

def evaluate (p : AsyncParams.Program) : Code Evaluation :=
  (inputsFor p).bind fun vs =>
    (initializeList p.globals p.definition.names p.definition.params vs).bind fun b =>
      .done ⟨vs,b⟩

theorem evaluate_iff : Runs machine (evaluate p) {} e t ↔
    AsyncParams.evaluate p = some e ∧ t = scope e := by
  rw [evaluate,Runs.bind_iff,AsyncParams.evaluation_iff]
  constructor
  · rintro ⟨vs,u,first,tail⟩
    obtain ⟨inputs,rfl⟩ := inputs_iff.mp first
    obtain ⟨b,v,run,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨bound,rfl⟩ := binding_iff.mp run
    cases done
    exact ⟨⟨inputs,bound⟩,rfl⟩
  · rintro ⟨⟨args,bound⟩,rfl⟩
    exact ⟨e.inputs,{},inputs_iff.mpr ⟨args,rfl⟩,Runs.bind_iff.mpr
      ⟨e.bound,_,binding_iff.mpr ⟨bound,rfl⟩,.done⟩⟩

def enter (p : AsyncParams.Program) (b : Binding) : Code Stage :=
  let body := checks p.globals p.definition.names p.definition.checks
  match b.fault with
  | some x => .done (.initFailed x)
  | none =>
    if p.form.generator then
      .read fun s =>
        .write {s with suspended := true} <|
          if p.isAsync then .read fun w =>
            insist w.suspended <|
              .write {w with suspended := false} (body.bind fun r => .done (.advanced r))
          else .done .suspended
    else body.bind fun r => .done (.ordinary r)

private theorem checked_body {ctor : AsyncParams.Body → Stage} {s : Frame} :
    Runs machine ((checks p.globals p.definition.names p.definition.checks).bind
        fun r => .done (ctor r)) s stage t ↔
      ctor (p.body s.scope) = stage ∧ s = t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨b,u,body,done⟩
    obtain ⟨rfl,rfl⟩ := checks_iff.mp body
    exact Runs.done_iff.mp done
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,checks_iff.mpr ⟨rfl,rfl⟩,.done⟩

theorem enter_iff :
    Runs machine (enter p e.bound) (scope e) stage t ↔
      p.stage e.bound = stage ∧ t = returned e stage := by
  rw [enter,AsyncParams.Program.stage]
  cases e.bound.fault with
  | some =>
    rw [Runs.done_iff]
    constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  | none =>
    dsimp only
    cases p.form.generator with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [checked_body]
      constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
    | true =>
      simp only [ite_true]
      rw [Runs.read_iff,Runs.write_iff]
      cases p.isAsync with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        rw [Runs.done_iff]
        constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
      | true =>
        simp only [ite_true]
        rw [Runs.read_iff,insist_iff,and_iff_right rfl,Runs.write_iff,checked_body]
        constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

def call (p : AsyncParams.Program) : Code (Evaluation × Stage) :=
  (evaluate p).bind fun e => (enter p e.bound).bind fun x => .done (e,x)

theorem call_iff : Runs machine (call p) {} (e,stage) t ↔
    AsyncParams.evaluate p = some e ∧ p.stage e.bound = stage ∧ t = returned e stage := by
  rw [call,Runs.bind_iff]
  constructor
  · rintro ⟨ev,u,first,tail⟩
    obtain ⟨computed,rfl⟩ := evaluate_iff.mp first
    obtain ⟨x,v,run,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨st,rfl⟩ := enter_iff.mp run
    cases done
    exact ⟨computed,st,rfl⟩
  · rintro ⟨computed,st,rfl⟩
    exact ⟨_,_,evaluate_iff.mpr ⟨computed,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,enter_iff.mpr ⟨st,rfl⟩,.done⟩⟩

end JsProof.Test262.AsyncParamsComposition
