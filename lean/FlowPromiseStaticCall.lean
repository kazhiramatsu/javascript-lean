import FlowPromiseStaticPrefix
import FlowPromiseTryAllocate
import FlowPromiseNativeGroup
import Test262PromiseStaticOperation

/-!
An invocation uses the allocated capability for the chosen method.
The withResolvers record retains both channels of that pair. No handler
is scheduled merely by constructing the record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseStaticComposition
open PromiseStatic
open PromiseTry (State)
open PromiseTryComposition (Code checks)
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

open PromiseMethod (World Pair)
open PromiseTryComposition (native)

def before (op : Method) : Code Unit :=
  match op with
  | .group _ => PromiseTryComposition.reserve
  | _ => .done ()

def create : Owner → Code Pair
  | .ordinary => PromiseTryComposition.allocate .base
  | .forwarding => PromiseTryComposition.allocate .sub
  | .counted => PromiseTryComposition.provision .sub

theorem before_eq (op : Method) (s : State) :
    store (before op) s = some (op.before s) := by cases op <;> rfl

theorem create_eq (owner : Owner) (s : State) :
    effect (create owner) s = some (s.world.fresh,owner.allocate s) := by
  cases owner <;> rfl

def operation (cap : Pair) (v : Values.Datum) : Method → PromiseMethodComposition.Small Unit
  | .group op => PromiseNative.empty cap op
  | .resolve => PromiseNative.attempt cap (.fulfilled (.scalar v))
  | .reject => PromiseNative.attempt cap (.rejected (.scalar v))
  | .withResolvers => .read fun w => .write (reserve w) (.done ())

theorem operation_eq (op : Method) (cap : Pair) (v : Values.Datum) (w : World) :
    store (operation cap v op) w = op.execute cap w v := by
  cases op with
  | group which => exact PromiseNative.empty_eq cap which w
  | resolve | reject => exact PromiseNative.attempt_eq ..
  | withResolvers => rfl

def returnResult (q : Request) (id : Nat) (cap : Pair) : Code Reply :=
  (PromiseTryComposition.log (.returned cap.dest)).bind fun _ =>
    .read fun t => .done ⟨t,q.owner.family,cap.dest,q.method.record id cap⟩

def start (q : Request) : Code Reply :=
  .read fun s =>
    (create q.owner).bind fun cap =>
      (native.lift id (operation cap q.input q.method)).bind fun _ =>
        returnResult q s.world.nextObject cap

theorem start_eq (q : Request) (s : State) :
    effect (start q) s =
      (q.method.execute s.world.fresh (q.owner.allocate s).world q.input).map
        (fun w => (q.reply s w,(q.reply s w).state)) := by
  rw [start,effect,Flow.Linear.sequence,create_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,Flow.Linear.lift_eq,Flow.Linear.store_effect,operation_eq]
  change (Option.map _ (Option.map (Prod.mk ())
    (q.method.execute s.world.fresh (q.owner.allocate s).world q.input)) >>= _) = _
  cases q.method.execute s.world.fresh (q.owner.allocate s).world q.input <;> rfl

def call (q : Request) : Code Reply := (before q.method).bind fun _ => start q

theorem call_eq (q : Request) (s : State) :
    effect (call q) s = (invoke s q).map (fun b => (b,b.state)) := by
  rw [call,Flow.Linear.resume,before_eq,invoke]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [start_eq]
  let t := q.method.before s
  cases q.method.execute t.world.fresh (q.owner.allocate t).world q.input <;> rfl

theorem call_iff {q : Request} {s : State} {b : Reply} :
    Flow.VM.Trace expansion (Flow.VM.start (call q) s)
      (Flow.VM.start (.done b) b.state) ↔ Invoked s q b := by
  rw [Flow.Linear.trace_iff,call_eq,← invoke_iff]
  cases invoke s q with
  | none => constructor <;> intro h <;> cases h
  | some a =>
    constructor
    · intro h; exact congrArg (fun pair => some pair.1) (Option.some.inj h)
    · intro h; cases h; rfl

end JsProof.Test262.PromiseStaticComposition
