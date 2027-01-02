import JModelAsyncWaitMail
import JModelAtomicEvents

/-!
Keep the throwing branch separate from all pending and immediate
normal results. For every stateful event handler, a caught failure
retains the prefix of coercion effects and never calls its resumer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitCatch
open Test262 Test262.AtomicAgent
open Flow.Linear (Code machine insist effect)
variable {env : Bindings} {v : View} {trial : Trial} {async : Bool}
  {f : Failure} {W : Type} {s t : W}

def caught (async : Bool) (v : View) (env : Bindings) (trial : Trial) : Code W Failure :=
  let c := trial.call async
  insist (c.valid v.layout env.definitions) <|
    match c.route v.layout env.definitions with
    | ⟨.done (.raised fault),history⟩ =>
      insist (decide (fault ≠ .test262Error ∨ env.nativeError = true)) <|
        .done ⟨fault,history,trial.status.render env fault⟩
    | _ => .blocked "no thrown value for the worker catch"

theorem caught_eq (async : Bool) (v : View) (env : Bindings) (trial : Trial) (s : W) :
    effect (caught async v env trial) s =
      (attempt async v env trial).map fun x => (x,s) := by
  unfold caught attempt
  dsimp only
  cases (trial.call async).valid v.layout env.definitions with
  | false => rfl
  | true =>
    cases (trial.call async).route v.layout env.definitions with
    | mk next log =>
      cases next with
      | pending => rfl
      | done a =>
        cases a with
        | zero => rfl
        | raised e =>
          let result : Failure := ⟨e,log,trial.status.render env e⟩
          let allowed := e ≠ .test262Error ∨ env.nativeError = true
          have gate (h : Decidable allowed) :
              effect (insist (@decide allowed h) (.done result)) s =
              ((@ite (Option Unit) allowed h (some ()) none).bind
                (fun _ => some result)).map (fun x => (x,s)) := by
            cases h <;> rfl
          exact gate (inferInstanceAs (Decidable (e ≠ .test262Error ∨ env.nativeError = true)))

theorem mapped {A : Type} {a : A} {o : Option A} :
    o.map (fun x => (x,s)) = some (a,t) ↔ o = some a ∧ s = t := by
  cases o with
  | none => exact ⟨fun h => (nomatch h),fun h => (by cases h.1)⟩
  | some _ => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

theorem caught_iff :
    Flow.Runs machine (caught async v env trial) s f t ↔ Caught async v env trial f ∧ s = t := by
  rw [Flow.Linear.runs_iff,caught_eq,mapped,AtomicAgent.caught_iff]

theorem effects (ran : Flow.Runs machine (caught async v env trial) s f t)
    {T : Type} (handler : AtomicWaitGate.Record T) (resume : WaitEvents.ResumePlan T) (w : T) :
    Flow.Runs machine
      (WaitEvents.execute ((trial.call async).route v.layout env.definitions) handler resume) w
      (.error f.fault) (f.history.foldl handler w) :=
  AsyncMachine.relation.mp (WaitEvents.stopped_iff.mp (caught_iff.mp ran).1.2.1 T handler resume w)

end JsProof.JSCert.Registered.AsyncWaitCatch
