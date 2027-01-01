import FlowLinearJobs
import Test262ModuleThen

/-! Allocate each continuation capability and register it against the
    previous capability before resolving the imported module. A detached
    async function has its own immediately settled promise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

abbrev Code := Flow.Linear.Code State
abbrev Job := Async.Job Reaction

def initial (w : World) : State := ⟨⟨w,0,0⟩,{},[],[],[]⟩

def setEngine (s : State) (e : Engine) := {s with engine := e}

def alloc : Code Nat := .read fun s =>
  .write (setEngine s s.engine.alloc) (.done s.engine.fresh)

def subscribe (source : Nat) (op : ModuleThen.Op) (target : Nat) : Code Unit :=
  .read fun s => fetch (s.engine.subscribe source ⟨op,target⟩) fun engine =>
    .write (setEngine s engine) (.done ())

def bind (source : Nat) : List ModuleThen.Op → Code Unit
  | [] => .done ()
  | op :: ops => alloc.bind fun target =>
    (subscribe source op target).bind fun _ => bind target ops

def settle (id : Nat) (out : Outcome) : Code Unit :=
  .read fun s => fetch (s.engine.settle id out) fun engine =>
    .write (setEngine s engine) (.done ())

def detached (r : Request) : Code Unit :=
  if r.program.frame == .asyncSide then alloc.bind fun id => settle id returned
  else .done ()

def launch (r : Request) : Code Unit :=
  alloc.bind fun root => (bind root r.operations).bind fun _ =>
    (detached r).bind fun _ => settle root returned

theorem bind_eq (source : Nat) (ops : List ModuleThen.Op) (s : State) :
    effect (bind source ops) s =
      (ModuleThen.bind s.engine source ops).map fun e => ((),setEngine s e) := by
  induction ops generalizing source s with
  | nil => rfl
  | cons op ops ih =>
    rw [bind,Flow.Linear.sequence,ModuleThen.bind]
    change effect ((subscribe source op s.engine.fresh).bind _) (setEngine s s.engine.alloc) = _
    rw [Flow.Linear.sequence,subscribe,effect]
    dsimp only [setEngine]
    cases s.engine.alloc.subscribe source ⟨op,s.engine.fresh⟩ with
    | none => rfl
    | some e => exact ih s.engine.fresh (setEngine s e)

theorem settle_eq (id : Nat) (v : Outcome) (s : State) :
    effect (settle id v) s = (s.engine.settle id v).map fun e => ((),setEngine s e) := by
  rw [settle,effect]
  cases s.engine.settle id v <;> rfl

theorem detached_eq (r : Request) (s : State) :
    effect (detached r) s =
      (if r.program.frame == .asyncSide then s.engine.alloc.settle s.engine.fresh returned
       else some s.engine).map fun e => ((),setEngine s e) := by
  rw [detached]
  cases r.program.frame == .asyncSide with
  | false => rfl
  | true => exact settle_eq _ _ (setEngine s s.engine.alloc)

theorem start_eq (r : Request) (w : World) :
    effect (launch r) (initial w) = (ModuleThen.initial r w).map (Prod.mk ()) := by
  let base : Engine := {}
  rw [launch,Flow.Linear.sequence,ModuleThen.initial]
  change effect ((bind 0 r.operations).bind _) (setEngine (initial w) base.alloc) = _
  rw [Flow.Linear.sequence,bind_eq]
  dsimp only [setEngine,initial]
  cases ModuleThen.bind base.alloc 0 r.operations with
  | none => rfl
  | some e =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
    rw [Flow.Linear.sequence,detached_eq]
    dsimp only
    cases r.program.frame == .asyncSide with
    | false =>
      change effect (settle 0 returned) _ = _
      rw [settle_eq]
      change _ = ((e.settle 0 returned) >>= fun next => some (setEngine (initial w) next)).map (Prod.mk ())
      dsimp only [setEngine]
      cases e.settle 0 returned <;> rfl
    | true =>
      cases e.alloc.settle e.fresh returned with
      | none => rfl
      | some next =>
        change effect (settle 0 returned) _ = _
        rw [settle_eq]
        dsimp only [setEngine]
        cases next.settle 0 returned <;> rfl

end JsProof.Test262.ModuleThenComposition
