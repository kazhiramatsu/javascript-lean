import FlowAsyncPromisePrototypePick
import FlowAsyncPromiseOrderDispatch
import FlowLinearPause
import Test262AsyncPromisePrototypeSetup

/-!
The own source element enters the ordinary combinator plan. The output
array is created when the element job runs. Both operations bypass the
inherited setter, including the status and value record of allSettled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist isolate)


def element (op : Product) : Code Heap Starting :=
  (read source zero).bind fun
    | .normal (.primitive v) =>
      (isolate base (AsyncPromiseOrderComposition.collect op.op [.scalar v])).bind fun out =>
        .read fun h => .done ⟨h,base.makeGroup op.op 1,out.2⟩
    | _ => .blocked "expected primitive element"

def indexed (op : Product) (v : Values.Datum) : Code Heap Starting :=
  protect.bind fun _ => (array source [.primitive v]).bind fun _ => element op

theorem indexed_eq (op : Product) (v : Values.Datum) :
    effect (indexed op v) initial = (beginIndexed op v).map fun out => (out,out.heap) := by
  rw [indexed,Flow.Linear.resume,protect_eq,beginIndexed]
  cases installSetter initial with
  | none => rfl
  | some edited =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,array_eq]
    cases allocate edited source [.primitive v] with
    | none => rfl
    | some a =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [element,Flow.Linear.sequence,read_eq]
      cases get a source zero with
      | none => rfl
      | some result =>
        obtain ⟨v,t⟩ := result
        cases v with
        | normal x =>
          cases x with
          | primitive x =>
            dsimp only [Option.bind_eq_bind,Option.bind]
            rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,AsyncPromiseOrderComposition.collect_eq]
            cases AsyncPromiseOrder.collect base op.op [.scalar x] <;> rfl
          | _ => rfl
        | _ => rfl

def createResult (op : Product) (v : Values.Datum) : Code Heap Unit :=
  .read fun h => .write (prepare h v op) <|
    (array result [cell v op]).bind fun _ =>
      pick.bind fun
        | .absent => .done ()
        | _ => .blocked "unexpected then method on result"

theorem create_eq (op : Product) (v : Values.Datum) (h : Heap) :
    store (createResult op v) h = materialize op h v := by
  rw [createResult,Flow.Linear.store_read,Flow.Linear.store_write,
    Flow.Linear.store_then,array_eq,materialize]
  cases allocate (prepare h v op) result [cell v op] with
  | none => rfl
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_bind,pick_eq]
    cases select a with
    | none => rfl
    | some p => obtain ⟨kind,_⟩ := p; cases kind <;> rfl

theorem one {S J : Type} (m : LinearJobs.Processor S J) (s : S) :
    store (LinearJobs.Launch.steps m 1) s = m.fifo.step s := by
  let x := LinearJobs.Launch.steps m 1
  have done : effect x s = (m.fifo.step s).map (Prod.mk ()) := by
    apply Flow.Linear.saved_eq
    intro t
    rw [Flow.Linear.runs_iff,LinearJobs.Launch.steps_iff,LinearJobs.prefix_succ]
    constructor
    · rintro ⟨u,h,k⟩
      cases LinearJobs.prefix_zero.mp k
      exact h
    · exact fun h => ⟨t,h,LinearJobs.prefix_zero.mpr rfl⟩
  change (effect x s).map Prod.snd = _
  rw [done]; cases m.fifo.step s <;> rfl

def receive (op : Product) (s : State) : Code Heap State :=
  match s.world.tasks.queue.head? with
  | some (_, .fulfilled (.scalar v)) =>
    (createResult op v).bind fun _ =>
      (isolate s (LinearJobs.Launch.steps AsyncPromiseOrderComposition.processor 1)).bind
        fun out => .done out.2
  | _ => .blocked "no element ready"

theorem receive_eq (op : Product) (h : Heap) (s : State) :
    effect (receive op s) h = (singleStep op h s).map Prod.swap := by
  unfold receive singleStep
  cases s.world.tasks.queue.head? with
  | none => rfl
  | some a =>
    obtain ⟨_,r⟩ := a
    cases r with
    | fulfilled r =>
      cases r with
      | scalar v =>
        dsimp only
        rw [Flow.Linear.resume,create_eq]
        cases materialize op h v with
        | none => rfl
        | some t =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,one]
          change (((AsyncPromiseOrder.engine.step s).map _).map _ >>= _) = _
          cases AsyncPromiseOrder.engine.step s <;> rfl
      | _ => rfl
    | rejected => rfl

end JsProof.Test262.AsyncPromisePrototypeComposition
