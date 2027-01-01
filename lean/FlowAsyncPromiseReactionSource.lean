import FlowAsyncPromiseReactionBody
import FlowAsyncTaskStore

/-!
Allocate, settle and subscribe on the actual task store. The constructor
getter runs before the destination allocation and is observed even if
the source has not settled. Registration does not deliver a reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseReactionComposition
open AsyncPromiseReaction hiding effect
open Async (Outcome)
open Flow.ShortSeries (compile finish)
open Flow.Linear (Code effect expansion store fetch insist)


def tasks : Flow.Linear.Projection (Async.State Reaction) Core :=
  Flow.Linear.projection Core.tasks (fun s a => {s with tasks := a})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def put (e : Event) : Code Core Unit := .read fun s => .write (s.note e) (.done ())

def settle (id : Nat) (r : Outcome) : Code Core Unit :=
  (AsyncTaskComposition.operation tasks (.settle id r)).bind fun _ => put (.settle id r)

theorem settle_eq (id : Nat) (r : Outcome) (s : Core) :
    store (settle id r) s = s.settle id r := by
  rw [settle,Flow.Linear.store_then,AsyncTaskComposition.operation_eq,Core.settle]
  change ((s.tasks.settle id r).map (tasks.put s) >>= _) = _
  cases s.tasks.settle id r <;> rfl

def source (r : Option Outcome) : Code Core Unit :=
  .read fun s => (AsyncTaskComposition.operation tasks .alloc).bind fun _ =>
    match r with
    | some v => settle s.tasks.fresh v
    | none => .done ()

theorem source_eq (r : Option Outcome) (s : Core) :
    store (source r) s = s.source r := by
  rw [source,Flow.Linear.store_read,Flow.Linear.store_then,AsyncTaskComposition.operation_eq]
  cases r with
  | none => rfl
  | some v => exact settle_eq _ _ s.alloc

def sources := Flow.Series.compile source

theorem sources_eq (rs : List (Option Outcome)) (s : Core) :
    store (sources rs) s = s.sources rs := by
  unfold sources
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [Flow.Series.compile,Flow.Linear.store_then,source_eq,Core.sources]
    cases s.source r with
    | none => rfl
    | some t => exact ih t

def install (cfg : Config) (id : Nat) (target : Target) : Code Core Unit :=
  .read fun s => .write (inspect cfg id s) <|
    (AsyncTaskComposition.operation tasks .alloc).bind fun _ =>
      (AsyncTaskComposition.operation tasks (.on id ⟨id,s.tasks.fresh,target⟩)).bind fun _ =>
        put (.registered id s.tasks.fresh)

theorem install_eq (cfg : Config) (id : Nat) (target : Target) (s : Core) :
    store (install cfg id target) s = register cfg id target s := by
  rw [install,Flow.Linear.store_read,Flow.Linear.store_write,Flow.Linear.store_then,
    AsyncTaskComposition.operation_eq]
  let u := (inspect cfg id s).alloc
  change store ((AsyncTaskComposition.operation tasks (.on id ⟨id,s.tasks.fresh,target⟩)).bind
    fun _ => put (.registered id s.tasks.fresh)) u = _
  rw [Flow.Linear.store_then,AsyncTaskComposition.operation_eq,register]
  change ((u.tasks.subscribe id ⟨id,s.tasks.fresh,target⟩).map (tasks.put u) >>= _) =
    (u.tasks.subscribe id ⟨id,s.tasks.fresh,target⟩ >>= _)
  cases u.tasks.subscribe id ⟨id,s.tasks.fresh,target⟩ <;> rfl

def link (cfg : Config) (id : Nat) : List Link → Code Core Unit
  | [] => .done ()
  | x :: xs => .read fun s => (install cfg id (.ordinary x)).bind fun _ =>
    link cfg s.tasks.fresh xs

theorem link_eq (cfg : Config) (id : Nat) (xs : List Link) (s : Core) :
    store (link cfg id xs) s = chain cfg s id xs := by
  induction xs generalizing s id with
  | nil => rfl
  | cons x xs ih =>
    rw [link,Flow.Linear.store_read,Flow.Linear.store_then,install_eq,chain]
    cases register cfg id (.ordinary x) s with
    | none => rfl
    | some t => exact ih s.tasks.fresh t

end JsProof.Test262.AsyncPromiseReactionComposition
