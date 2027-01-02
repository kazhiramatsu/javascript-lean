import JModelModuleIndirectLaunch

/-!
Four bounded loader schedules give two queue orders. A mismatch
may briefly be unhandled if the inner promise settled before the
async callback was adopted. Forward and final observation still run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndirectSteps
open Test262 Test262.DynamicIndirect
open HandledThen (tick tick_eq report report_eq)
open Flow (Runs)
open Flow.Linear (Code machine effect)
variable {time : Timing} {passed : Bool} {s t : Engine} {r : Report} {id : Nat}

def progress (time : Timing) (passed : Bool) : Code Engine Unit :=
  let resumeJob := fun e => resume e passed
  let settle := fun (e : Engine) => e.settle 1 inner
  match time with
  | .innerFirst | .outerFirst => tick resumeJob <| tick adopt (.done ())
  | .beforeAdoption => tick settle <| tick adopt <| tick resumeJob (.done ())
  | .afterAdoption => tick adopt <| tick settle <| tick resumeJob (.done ())

theorem one (f : Engine → Option Engine) :
    effect (tick f (.done ())) s = (f s).map (Prod.mk ()) := by
  rw [tick_eq]
  cases f s <;> rfl

theorem two (f g : Engine → Option Engine) :
    effect (tick f (tick g (.done ()))) s = (f s >>= g).map (Prod.mk ()) := by
  rw [tick_eq]
  cases f s with
  | none => rfl
  | some next => exact one (s := next) g

theorem three (f g h : Engine → Option Engine) :
    effect (tick f (tick g (tick h (.done ())))) s =
    (f s >>= fun x => g x >>= h).map (Prod.mk ()) := by
  rw [tick_eq]
  cases f s with
  | none => rfl
  | some next => exact two (s := next) g h

theorem progress_eq :
    effect (progress time passed) s = (proceed time s passed).map (Prod.mk ()) := by
  cases time with
  | innerFirst | outerFirst => exact two (fun e => resume e passed) adopt
  | beforeAdoption => exact three (fun e => e.settle 1 inner) adopt (fun e => resume e passed)
  | afterAdoption => exact three adopt (fun e => e.settle 1 inner) (fun e => resume e passed)

def jobs (time : Timing) (id : Nat) (passed : Bool) : Code Engine Report :=
  (IndirectLaunch.setup time).bind fun _ =>
    (IndirectLaunch.dispatch id).bind fun _ =>
      (progress time passed).bind fun _ =>
        tick forward (report DynamicIndirect.done Report.state)

theorem jobs_eq :
    effect (jobs time id passed) {} = (drive time id passed).map (fun r => (r,r.state)) := by
  rw [jobs,Flow.Linear.sequence,IndirectLaunch.setup_eq,drive]
  cases startJobs time with
  | none => rfl
  | some first =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [Flow.Linear.sequence,IndirectLaunch.dispatch_eq]
    cases launch first id with
    | none => rfl
    | some second =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [Flow.Linear.sequence,progress_eq]
      cases proceed time second passed with
      | none => rfl
      | some third =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        rw [tick_eq]
        cases forward third with
        | none => rfl
        | some fourth => exact report_eq DynamicIndirect.done Report.state fourth

theorem jobs_iff :
    Runs machine (jobs time id passed) {} r r.state ↔ drive time id passed = some r := by
  rw [Flow.Linear.runs_iff,jobs_eq]
  cases drive time id passed with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h⟩
  | some => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem traced (run : Runs machine (jobs time 1 passed) {} r r.state) :
    Trace time passed r := by
  obtain ⟨a,ran,ok⟩ := DynamicIndirect.trace time passed
  cases Option.some.inj (ran.symm.trans (jobs_iff.mp run))
  exact ok

theorem temporary (run : Runs machine (jobs time 1 false) {} r r.state)
    (ready : time.ready = true) :
    ∃ e s u v, Paused time e s ∧ Runs machine (tick (fun x => resume x false) (.done ())) s () u ∧
      u.unhandled = [4] ∧ Runs machine (tick adopt (.done ())) u () v ∧ v.unhandled = [] ∧
      r.state.unhandled = [] := by
  have complete := traced run
  obtain ⟨e,s,_,_,h,_⟩ := complete.execution
  obtain ⟨u,resumed,bad,v,adopted,ok,_⟩ := h.transient ready
  refine ⟨e,s,u,v,h,?_,bad,?_,ok,complete.last.handled⟩
  · rw [Flow.Linear.runs_iff,one,resumed]; rfl
  · rw [Flow.Linear.runs_iff,one,adopted]; rfl

end JsProof.JSCert.Registered.IndirectSteps
