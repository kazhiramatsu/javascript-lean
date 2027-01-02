import JModelAsyncExecutor

/-!
Execute up to the first return, throw or await. Suspension first creates
or reuses the awaited promise. It then records the pause and subscribes
the exact frame, mode and remaining instructions without running them.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear
open Async (Instruction Stop)

def segment (arg : Async.Value) (fallback : Async.Outcome) : List Instruction → Op Stop
  | [] => .done (.finish fallback)
  | .effect op :: more => (perform arg op).bind fun result =>
      match result with
      | none => segment arg fallback more
      | some e => .done (.finish (.rejected e))
  | .exit reject x :: _ => (evaluate arg x).bind fun v =>
      .done (.finish (Async.outcome reject v))
  | .pause mode input :: more => .done (.suspend mode input more)

theorem segment_eq (arg : Async.Value) (fallback : Async.Outcome) (body : List Instruction)
    (s : Store) : effect (segment arg fallback body) s = Async.segment arg fallback s body := by
  induction body generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | pause => rfl
    | exit reject x =>
      rw [segment,sequence,eval_eq,Async.segment]
      rcases s.eval arg x with _ | ⟨_,_⟩ <;> rfl
    | effect op =>
      rw [segment,sequence,perform_eq,Async.segment]
      rcases s.effect arg op with _ | ⟨r,t⟩
      · rfl
      cases r with
      | none => exact ih t
      | some => rfl

def suspend (f : Async.Frame) (mode : Async.Mode) (input : Async.Start)
    (rest : List Instruction) : Op Unit :=
  (start f.arg input).bind fun id =>
    (changeStore fun t => t.push (.pause f.dest id)).bind fun _ =>
      update fun t => t.subscribe id (.resume f mode rest)

theorem suspend_eq (f : Async.Frame) (mode : Async.Mode) (input : Async.Start)
    (rest : List Instruction) (s : Store) :
    effect (suspend f mode input rest) s =
      (Async.suspend f s mode input rest).map (Prod.mk ()) := by
  rw [suspend,sequence,start_eq,Async.suspend]
  rcases Async.start s f.arg input with _ | ⟨id,t⟩
  · rfl
  exact update_eq (fun u => u.subscribe id (.resume f mode rest)) (t.push (.pause f.dest id))

theorem suspended {f : Async.Frame} {mode : Async.Mode} {input : Async.Start}
    {rest : List Instruction} {s t : Store} :
    AsyncMachine.Ends (suspend f mode input rest) s () t ↔
      ∃ id u, AsyncMachine.Ends (start f.arg input) s id u ∧
        (u.push (.pause f.dest id)).subscribe id (.resume f mode rest) = some t := by
  rw [suspend,AsyncMachine.bind]
  refine exists_congr fun id => exists_congr fun u => and_congr_right fun _ => ?_
  rw [AsyncMachine.relation,runs_iff]
  change effect (update fun v => v.subscribe id (.resume f mode rest))
    (u.push (.pause f.dest id)) = _ ↔ _
  rw [update_eq]
  cases (u.push (.pause f.dest id)).subscribe id (.resume f mode rest) <;>
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.JSCert.Registered.AsyncScript
