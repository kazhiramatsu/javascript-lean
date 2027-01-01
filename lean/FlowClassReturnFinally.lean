import FlowClassReturnOps
import Test262ClassReturnControl

/-! A catch receives only exceptions. Cleanup starts in the resulting
    state regardless of the previous completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ReturnFlow
open Values Objects Derived
open Flow (Runs)
open Flow.Effect (Implements)

def handle (d : Definition) (handler : Option (String × List Derived.Op)) :
    Derived.Exit → Status
  | .raised reason =>
    match handler with
    | some (_,ops) => (record .caught).bind fun _ => many (execute d) ops
    | none => .done (.raised reason)
  | other => .done other

theorem handle_iff (d : Definition) (handler) (prior) :
    Implements machine (handle d handler prior)
      (fun s => Derived.handle d (prior,s) handler) := by
  intro s out t
  cases prior with
  | raised =>
    rcases handler with _|⟨name,ops⟩
    · exact Implements.done _
    · rw [handle,record,update_bind]
      exact ops_iff _ _
  | _ => cases handler <;> exact Implements.done _

def cleanup (d : Definition) (block : Option (List Derived.Op)) (prior : Derived.Exit) : Status :=
  match block with
  | none => .done prior
  | some ops =>
    (record .finallyBody).bind fun _ =>
    (many (execute d) ops).bind fun
      | .normal => .done prior
      | abrupt => .done abrupt

theorem cleanup_iff (d : Definition) (block) (prior) :
    Implements machine (cleanup d block prior)
      (fun s => Derived.finalize d (prior,s) block) := by
  intro s out t
  cases block with
  | none => exact Implements.done _
  | some xs =>
    rw [cleanup,record,update_bind]
    apply bound (g := fun last => some (combineFinally prior last)) (ops_iff d xs)
    intro last
    cases last <;> exact Implements.done _

def attempt (d : Definition) (a : Derived.Attempt) : Status :=
  (many (execute d) a.body).bind fun prior =>
  (handle d a.handler prior).bind (cleanup d a.finalizer)

theorem attempt_iff (d : Definition) (a : Derived.Attempt) :
    Implements machine (attempt d a) (fun s => Derived.attempt d s a) := by
  apply bound (g := fun prior => do
    let handled ← Derived.handle d prior a.handler
    Derived.finalize d handled a.finalizer) (ops_iff d a.body)
  intro prior
  exact bound (g := fun e => Derived.finalize d e a.finalizer)
    (handle_iff d a.handler prior) (cleanup_iff d a.finalizer)

theorem normal_cleanup {d prior xs t} {s : State}
    (ok : Runs machine (many (execute d) xs) (s.note .finallyBody) .normal t) :
    Runs machine (cleanup d (some xs) prior) s prior t :=
  (cleanup_iff d _ prior).mpr (finally_returns ((ops_iff d xs).mp ok))

theorem abrupt_cleanup {d xs t why} {s : State}
    (fail : Runs machine (many (execute d) xs) (s.note .finallyBody) (.raised why) t)
    (prior : Derived.Exit) :
    Runs machine (cleanup d (some xs) prior) s (.raised why) t := by
  rw [cleanup,record,update_bind]
  exact Runs.bind_iff.mpr ⟨_,_,fail,.done⟩

end JsProof.Test262.Classes.ReturnFlow
