import FlowAsyncPromiseFinallyCheck
import Test262AsyncPromiseFinallyDispatch

/-!
Prepare the optional second promise before registering the cleanup
path. A route can only continue on the child of the last successful
registration. A denied application has no result capability.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def prepare (f : File) : Code Unit :=
  match f with
  | .reuse b n .. =>
    (beginWith f.family f.origin (Async.outcome b (PromiseMethod.number n))).bind fun _ => .done ()
  | _ => .done ()

theorem prepare_eq (f : File) (s : State) : store (prepare f) s = f.prepare s := by
  cases f with
  | reuse b n total hits index =>
    rw [prepare,Flow.Linear.store_bind,beginWith_eq,File.prepare]
    let f := File.reuse b n total hits index
    change (immediate s f.family f.origin _ >>= _) = (immediate s f.family f.origin _ >>= _)
    cases immediate s f.family f.origin (Async.outcome b (PromiseMethod.number n)) <;> rfl
  | _ => rfl

def registerNext (f : File) (id : Nat) : List Route → Code Unit
  | [] => .done ()
  | r :: rest =>
    (wrap f id r).bind fun
      | .denied _ => .blocked "missing chained promise"
      | .entered p => registerNext f p.dest rest

theorem next_eq (f : File) (id : Nat) (xs : List Route) (s : State) :
    store (registerNext f id xs) s = registerAll f s id xs := by
  induction xs generalizing id s with
  | nil => rfl
  | cons r xs ih =>
    rw [registerNext,Flow.Linear.store_bind,wrap_eq,registerAll]
    cases register f s id r with
    | none => rfl
    | some a =>
      obtain ⟨app,t⟩ := a
      cases app with
      | denied => rfl
      | entered child => exact ih child.dest t

def initial (f : File) : State := {world := initialWorld f}

def launch (f : File) : Code Unit :=
  (beginWith f.family f.origin f.initial).bind fun id =>
    (prepare f).bind fun _ => registerNext f id f.routes

theorem launch_eq (f : File) : store (launch f) (initial f) = f.launch := by
  rw [launch,Flow.Linear.store_bind,beginWith_eq,File.launch,← show initial f =
    { world := initialWorld f } from rfl]
  cases immediate (initial f) f.family f.origin f.initial with
  | none => rfl
  | some a =>
    obtain ⟨id,s⟩ := a
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_then,prepare_eq]
    cases f.prepare s with
    | none => rfl
    | some t => exact next_eq f id f.routes t

end JsProof.Test262.AsyncPromiseFinallyComposition
