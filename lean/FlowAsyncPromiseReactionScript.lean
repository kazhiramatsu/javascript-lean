import FlowAsyncPromiseReactionSource

/-!
Direct requests, delayed registration and callbacks share a single
fall-through rule. A delayed block is registered on a fresh fulfilled
source before any listeners for its own result are attached.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


def resume (x : Code Core Unit) : Step := x.bind fun _ => .done none

theorem resume_eq (x : Code Core Unit) (s : Core) :
    effect (resume x) s = advance (store x s) := by
  rw [resume,Flow.Linear.resume]
  rfl

def perform (cfg : Config) (f : Frame) : Action → Step
  | .effect x => command cfg f x
  | .resolve id r => resume (settle id r)
  | .chain id links => resume (link cfg id links)

theorem perform_eq (cfg : Config) (f : Frame) (x : Action) (s : Core) :
    effect (perform cfg f x) s = act cfg f s x := by
  cases x with
  | effect x => exact command_eq cfg f s x
  | resolve => rw [perform,resume_eq,settle_eq]; rfl
  | chain => rw [perform,resume_eq,link_eq]; rfl

theorem proceed_eq {A : Type} {plan : A → Step} {one : Core → A → Option Progress}
    (law : ∀ x s, effect (plan x) s = one s x) (xs : List A) (s : Core) :
    effect (finish plan Async.unitResult xs) s = proceed one s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.ShortSeries.next,law,proceed]
    cases one s x with
    | none => rfl
    | some p =>
      obtain ⟨_|v,t⟩ := p
      · exact ih t
      · rfl

def defer (cfg : Config) (code : List Action) (links : List Link) : Code Core Unit :=
  .read fun s => (source (some Async.unitResult)).bind fun _ => .read fun t =>
    (install cfg s.tasks.fresh (.deferred code)).bind fun _ => link cfg t.tasks.fresh links

theorem defer_eq (cfg : Config) (code : List Action) (links : List Link) (s : Core) :
    store (defer cfg code links) s = tick cfg s code links := by
  rw [defer,Flow.Linear.store_read,Flow.Linear.store_then,source_eq,tick]
  cases s.source (some Async.unitResult) with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_read,Flow.Linear.store_then,install_eq]
    cases register cfg s.tasks.fresh (.deferred code) t with
    | none => rfl
    | some u => exact link_eq cfg t.tasks.fresh links u

def statement (cfg : Config) : Top → Step
  | .action x => perform cfg scriptFrame x
  | .later code links => resume (defer cfg code links)

theorem statement_eq (cfg : Config) (x : Top) (s : Core) :
    effect (statement cfg x) s = top cfg s x := by
  cases x with
  | action a => exact perform_eq cfg scriptFrame a s
  | later => rw [statement,resume_eq,defer_eq]; rfl

def scriptCode (p : AsyncPromiseReaction.Program) (strict : Bool) : Code Core Outcome :=
  (sources p.sources).bind fun _ => finish (statement (p.config strict)) Async.unitResult p.code

theorem script_eq (p : AsyncPromiseReaction.Program) (strict : Bool) :
    effect (scriptCode p strict) {} = p.launch strict := by
  rw [scriptCode,Flow.Linear.resume,sources_eq,AsyncPromiseReaction.Program.launch]
  cases Core.sources {} p.sources with
  | none => rfl
  | some t => exact proceed_eq (statement_eq (p.config strict)) p.code t

end JsProof.Test262.AsyncPromiseReactionComposition
