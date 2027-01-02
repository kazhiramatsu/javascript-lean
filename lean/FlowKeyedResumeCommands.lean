import FlowKeyedResumeDispatch

/-!
Collection creation precedes the first binding. Reassignment, saving
and discarding results, and checking TypeError all preserve the receiver
state produced by the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeComposition
open Values Objects Flow.Linear KeyedResume
open GeneratorMeta (V key)
open KeyedIterator (Iterator State View iterProto nextId method)
open KeyedTable (Brand bound)
open KeyedIteratorComposition (data ask ask_eq)
open Generator (Phase Located Valid)
open KeyedGate (Trace)
variable {s t : State} {x : String} {i : ObjectId} {v : V} {r : Receiver}
  {b : Brand} {g : Located Iterator} {out : Objects.Completion V} {form : Option View}
  {p : KeyedResume.Program} {a : Action} {xs ys : List Action} {strict : Bool}


def setup (p : KeyedResume.Program) : Plan Unit :=
  (data.lift id (KeyedTableComposition.constructPlan (.direct p.kind) p.items)).bind fun v =>
  modify fun t => assign t p.name v

theorem setup_eq (p : KeyedResume.Program) : store (setup p) initial = prepare p := by
  rw [setup,store_bind,lift_eq,KeyedTableComposition.construct_eq,prepare]
  dsimp only [data,projection]
  cases KeyedTable.construct initial.data (.direct p.kind) p.items <;> rfl

theorem setup_iff : Trace (setup p) initial () s ↔ Prepared p s := by
  rw [Trace,store_trace,setup_eq,prepared_iff]

def createPlan (x : String) (declare : Bool) (form : Option View) : Plan Unit :=
  .read fun s =>
  insist (allowed s declare) <|
  fetch (bound s.data x) fun owner =>
  (spawnPlan owner form).bind fun i => modify fun t => assign t "iterator" (.object i)

theorem create_eq (x : String) (d : Bool) (form : Option View) (s : State) :
    store (createPlan x d form) s = create s x d form := by
  rw [createPlan,store_read,store_test,create]
  apply continue_eq;intro _
  apply store_lookup;intro owner
  apply store_on (spawn_eq ..);intro _ _;rfl

def check (x : String) (r : Receiver) (e : Expect) : Plan Unit :=
  (call x r).bind fun answer =>
  match e,answer with
  | .discard,.normal _ | .typeError,.typeError => .done ()
  | .save,.normal v => .read fun t =>
    insist (KeyedTable.writable t.data .update "result") (.write (assign t "result" v) (.done ()))
  | _,_ => .blocked "unexpected next completion"

theorem check_eq (x : String) (r : Receiver) (e : Expect) (s : State) :
    store (check x r e) s = observe s x r e := by
  rw [check,observe]
  apply store_on (call_eq ..);intro out t
  cases e <;> cases out <;> first | rfl | (dsimp only;rw [store_read,store_test];rfl)

def command (x : String) : Action → Plan Unit
  | .regular cmd => KeyedIteratorComposition.command cmd
  | .create d form => createPlan x d form
  | .call r e => check x r e

theorem command_eq (x : String) (s : State) (a : Action) : store (command x a) s = step s x a := by
  cases a with
  | regular => exact KeyedIteratorComposition.command_eq ..
  | create => exact create_eq ..
  | call => exact check_eq ..

theorem command_iff : Trace (command x a) s () t ↔ Step s x t a := by
  rw [Trace,store_trace,command_eq,step_iff]

end JsProof.Test262.KeyedResumeComposition
