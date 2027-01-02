import JModelAsyncSegment

/-!
A finally body can itself suspend. Its saved activation carries the
previous result as fallback and clears the cleanup field. Normal exit
restores that result and an explicit return or throw replaces it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncScript
open Test262 Flow.Linear
open Async (Stop Instruction)

def cleanupFrame (f : Async.Frame) (r : Async.Outcome) : Async.Frame :=
  {f with cleanup := none,fallback := r}

def finish (f : Async.Frame) : Stop → Op Unit
  | .finish r => settle f.dest r
  | .suspend mode input rest => suspend f mode input rest

def unwind (f : Async.Frame) : Stop → Op Unit
  | .finish r =>
    match f.cleanup with
    | none => settle f.dest r
    | some code => (segment f.arg r code).bind (finish (cleanupFrame f r))
  | .suspend mode input rest => suspend f mode input rest

def execute (f : Async.Frame) (code : List Instruction) :=
  (segment f.arg f.fallback code).bind (unwind f)

def resume (f : Async.Frame) (mode : Async.Mode) (code : List Instruction) :
    Async.Outcome → Op Unit
  | .rejected e => unwind f (.finish (.rejected e))
  | .fulfilled v =>
    match mode with
    | .discard => execute f code
    | .ret => unwind f (.finish (.fulfilled v))
    | .raise => unwind f (.finish (.rejected v))

variable (f : Async.Frame) (s : Store)

theorem finish_eq (stop : Stop) :
    effect (finish f stop) s = (Async.finish f s stop).map (Prod.mk ()) := by
  cases stop with
  | finish r => exact update_eq (fun u => u.settle f.dest r) s
  | suspend => exact suspend_eq _ _ _ _ _

theorem unwind_eq (stop : Stop) :
    effect (unwind f stop) s = (Async.complete f s stop).map (Prod.mk ()) := by
  cases stop with
  | suspend => exact suspend_eq _ _ _ _ _
  | finish r =>
    rw [unwind,Async.complete]
    cases f.cleanup with
    | none => exact update_eq (fun u => u.settle f.dest r) s
    | some code =>
      dsimp only
      rw [sequence,segment_eq]
      rcases Async.segment f.arg r s code with _ | ⟨stop,t⟩
      · rfl
      exact finish_eq (cleanupFrame f r) t stop

theorem execute_eq (code : List Instruction) :
    effect (execute f code) s = (Async.execute f s code).map (Prod.mk ()) := by
  rw [execute,sequence,segment_eq,Async.execute]
  rcases Async.segment f.arg f.fallback s code with _ | ⟨stop,t⟩
  · rfl
  exact unwind_eq f t stop

theorem resume_eq (mode : Async.Mode) (code : List Instruction) (r : Async.Outcome) :
    effect (resume f mode code r) s = (Async.resume f s mode code r).map (Prod.mk ()) := by
  cases r with
  | rejected e => exact unwind_eq f s (.finish (.rejected e))
  | fulfilled v =>
    cases mode with
    | discard => exact execute_eq f s code
    | ret => exact unwind_eq f s (.finish (.fulfilled v))
    | raise => exact unwind_eq f s (.finish (.rejected v))

theorem saved {mode : Async.Mode} {input : Async.Start} {rest : List Instruction}
    {t : Store} (r : Async.Outcome) (code : f.cleanup = some (.pause mode input :: rest)) :
    AsyncMachine.Ends (unwind f (.finish r)) s () t ↔
    ∃ id u, AsyncMachine.Ends (start f.arg input) s id u ∧
      (u.push (.pause f.dest id)).subscribe id (.resume (cleanupFrame f r) mode rest) = some t := by
  rw [unwind,code]
  exact suspended (f := cleanupFrame f r)

theorem restored (prior : Async.Outcome) (v : Async.Value) {t : Store} :
    AsyncMachine.Ends (resume (cleanupFrame f prior) .discard [] (.fulfilled v)) s () t ↔
      s.settle f.dest prior = some t :=
  AsyncMachine.modify_iff (f := fun s : Store => s.settle f.dest prior)

theorem replaced (prior : Async.Outcome) (v : Async.Value) (rest : List Instruction)
    (mode : Async.Mode) {t : Store} :
    AsyncMachine.Ends (resume (cleanupFrame f prior) mode rest (.rejected v)) s () t ↔
      s.settle f.dest (.rejected v) = some t :=
  AsyncMachine.modify_iff (f := fun s : Store => s.settle f.dest (.rejected v))

end JsProof.JSCert.Registered.AsyncScript
