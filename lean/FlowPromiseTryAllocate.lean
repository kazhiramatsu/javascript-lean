import FlowPromiseTryProbe
import FlowPromiseNativeTry

/-!
Allocate through the shared native implementation. A counted subclass
exposes the executor and increments its counter before the callback.
Neither the save nor the counter edit can change the allocated pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTryComposition
open PromiseTry
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

open AsyncPromiseTry (Family)
open PromiseMethod (World Pair)

def native : Flow.Linear.Projection World State :=
  Flow.Linear.projection State.world (fun s w => {s with world := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def allocate (k : Family) : Code Pair :=
  (native.lift id PromiseNative.grant).bind fun cap =>
    (log (.allocated k cap.dest)).bind fun _ => .done cap

def expose (cap : Pair) : Code Unit :=
  .read fun s =>
    .write {s.log (.saved ⟨cap⟩) with saved := some ⟨cap⟩} <|
      .read fun t =>
        .write {t.log (.increment (t.count+1)) with count := t.count+1} (.done ())

def provision (k : Family) : Code Pair :=
  (allocate k).bind fun cap =>
    match k with
    | .base => .done cap
    | .sub => (expose cap).bind fun _ => .done cap

theorem allocate_eq (k : Family) (s : State) :
    effect (allocate k) s = some (s.world.fresh,PromiseTry.allocated s k) := rfl

theorem provision_eq (k : Family) (s : State) :
    effect (provision k) s = some (s.world.fresh,prepare s k) := by
  cases k <;> rfl

def callback (k : Family) (cap : Pair) : Code Built :=
  (log .callback).bind fun _ =>
    (native.lift id (PromiseNative.perform cap k [] emptyCallback)).bind fun actual =>
      (log (.returned cap.dest)).bind fun _ => .read fun t => .done ⟨actual,t⟩

def construct (k : Family) : Code Built := (provision k).bind (callback k)

theorem construct_eq (k : Family) (s : State) :
    effect (construct k) s = (build s k).map (fun b => (b,b.state)) := by
  rw [construct,Flow.Linear.sequence,provision_eq,build]
  dsimp only [Option.bind_eq_bind,Option.bind,callback]
  rw [Flow.Linear.resume]
  change effect ((native.lift id (PromiseNative.perform s.world.fresh k [] emptyCallback)).bind _)
    ((prepare s k).log .callback) = _
  rw [Flow.Linear.sequence,Flow.Linear.lift_eq,PromiseNative.perform_eq]
  let ready := (prepare s k).world
  let result := AsyncPromiseTry.call ready [] emptyCallback
  change ((Option.map (fun z : AsyncPromiseTry.Invocation × World => (id z.1, native.put ((prepare s k).log .callback) z.2))
      ((result.2.attempt s.world.fresh result.1).map _)) >>= _) = _
  cases result.2.attempt s.world.fresh result.1 <;> rfl

theorem construct_iff {s : State} {k : Family} {b : Built} :
    Flow.VM.Trace expansion (Flow.VM.start (construct k) s)
      (Flow.VM.start (.done b) b.state) ↔ Constructed s k b := by
  rw [Flow.Linear.trace_iff,construct_eq,← build_iff]
  cases build s k with
  | none => constructor <;> intro h <;> cases h
  | some a =>
    constructor
    · intro h
      exact congrArg (fun x => some x.1) (Option.some.inj h)
    · intro h; cases h; rfl

end JsProof.Test262.PromiseTryComposition
