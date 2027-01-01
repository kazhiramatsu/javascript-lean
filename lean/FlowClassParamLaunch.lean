import FlowClassParamBind

/-! Compute actuals in the caller before reserving parameter names. The
    generator and ordinary cases share the same parameter transitions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.Defaults.ParameterFlow
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow (Runs)

def reserve (ps : List Formal) : Code Cells :=
  Flow.Events.compile (fun p => .done (p.name,none)) ps

theorem reserved (ps e) :
    effect (reserve ps) e = some ((Env.enter e.globals ps).locals,e) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    unfold reserve at *
    rw [Flow.Events.compile,sequence,effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ih]
    rfl

def enter (ps : List Formal) : Code Unit :=
  (reserve ps).bind fun cells => .read fun e => .write ⟨e.globals,cells⟩ (.done ())

theorem enter_iff {ps s t} :
    Runs machine (enter ps) s () t ↔ t = Env.enter s.globals ps := by
  rw [Flow.Linear.runs_iff,enter,sequence,reserved]
  constructor
  · intro eq; cases eq; rfl
  · rintro rfl; rfl

def frame : Launch → Env
  | .entered e | .suspended e | .failed _ e => e

theorem dispatched (site e status) : frame (dispatch site e status) = e := by
  cases status with
  | raised => rfl
  | value v => cases v; rw [dispatch]; cases site.deferred <;> rfl

def launch (p : Program) : Code Launch :=
  (arguments p.call.args).bind fun args =>
  (enter p.params).bind fun _ =>
  (bindAll p.params args).bind fun status =>
  .read fun e => .done (dispatch p.callee.site e status)

theorem launch_iff {p l t} :
    Runs machine (launch p) (outer p.setup) l t ↔ Started p l ∧ t = frame l := by
  rw [launch,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨args,_,actualsRun,rest⟩
    obtain ⟨provided,rfl⟩ := (Flow.Linear.returning (argument_list ..)).mp actualsRun
    obtain ⟨⟨⟩,_,init,rest⟩ := Flow.Runs.bind_iff.mp rest
    cases enter_iff.mp init
    obtain ⟨status,after,binding,done⟩ := Flow.Runs.bind_iff.mp rest
    cases done with
    | read step =>
      cases step
      exact ⟨⟨args,status,_,provided,bound_iff.mp binding,rfl⟩,(dispatched ..).symm⟩
  · rintro ⟨⟨args,status,after,provided,binding,rfl⟩,rfl⟩
    rw [dispatched]
    exact ⟨args,_,(Flow.Linear.returning (argument_list ..)).mpr ⟨provided,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(),_,enter_iff.mpr rfl,
      Flow.Runs.bind_iff.mpr ⟨status,_,bound_iff.mpr binding,.read .done⟩⟩⟩

end JsProof.Test262.Defaults.ParameterFlow
