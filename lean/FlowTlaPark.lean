import FlowTlaExpression
import Test262TlaIterator

/-! The async-from-sync adapter reserves its result slot before
resolving the item. Both reactions register before the first job is
removed, so the item cannot reach the body before unwrapping. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TlaComposition
open ModuleAwait (Clock World Program Decl Expr Operand Iteration LoopHead V Outcome normal)
open Flow.Linear (Code effect store expansion machine fetch insist lookup sequence test
  store_read store_write store_test store_bind store_then store_fetch)

def parked (v : V) : Code ModuleAwait.Queue Nat :=
  .read fun s =>
    (AsyncTaskComposition.operation bare .alloc).bind fun _ =>
      (register .unwrap v).bind fun _ =>
        (AsyncTaskComposition.operation bare (.on s.fresh .next)).bind fun _ =>
          .done s.fresh

def park (v : V) : Timed Nat :=
  .read fun c => insist c.engine.queue.isEmpty (engine.lift id (parked v))

theorem parked_eq (s : ModuleAwait.Queue) (v : V) :
    effect (parked v) s = do
      let (id,u) ← ModuleAwait.resolve s.alloc v
      let t ← u.subscribe id .unwrap
      let z ← t.subscribe s.fresh .next
      return (s.fresh,z) := by
  rw [parked,effect,Flow.Linear.resume,AsyncTaskComposition.alloc_eq]
  dsimp only [bare,Flow.Linear.projection,id,Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,register_eq]
  cases ModuleAwait.resolve s.alloc v with
  | none => rfl
  | some p =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases p.2.subscribe p.1 .unwrap with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,AsyncTaskComposition.subscribed_eq]
      dsimp only [bare,Flow.Linear.projection,id]
      cases t.subscribe s.fresh .next <;> rfl

theorem park_eq (c : Clock) (v : V) :
    effect (park v) c = ModuleAwait.parkNext c v := by
  rw [park,effect,test,Flow.Linear.lift_eq,parked_eq,ModuleAwait.parkNext]
  dsimp only [engine,Flow.Linear.projection,id]
  cases c.engine.queue.isEmpty with
  | false => rfl
  | true =>
    cases ModuleAwait.resolve c.engine.alloc v with
    | none => rfl
    | some p =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases p.2.subscribe p.1 .unwrap with
      | none => rfl
      | some t =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        cases t.subscribe c.engine.fresh .next <;> rfl

def wake (k : ModuleAwait.Turn) : Action := clock.lift id (resume k)

theorem wake_eq (w : World) (k : ModuleAwait.Turn) :
    effect (wake k) w =
      (ModuleAwait.resume w.clock k).map (fun p => (p.1,{w with clock := p.2})) := by
  rw [wake,Flow.Linear.lift_eq,resume_eq]; rfl

def unpack : Outcome → Action
  | .rejected e => .done (.rejected e)
  | .fulfilled obj => .read fun w => match w.atRef obj with
    | some (.iteratorResult v false) => .done (.fulfilled v)
    | _ => .blocked "invalid item record"

def next (id : Nat) (r : Outcome) : Action :=
  .read fun w =>
    let (wrapped,t) := ModuleAwait.packageResult w r
    .write t <| (AsyncTaskComposition.operation integrated (.settle id wrapped)).bind fun _ =>
      (wake .next).bind unpack

def unwrap (id : Nat) : Action := (wake .unwrap).bind (next id)

end JsProof.Test262.TlaComposition
