import ObjectTypedImmutable
import ObjectTypedSpecies

/-!
TC39 Immutable ArrayBuffers proposal, §§23.2.4.1–2.
TypedArrayCreateFromConstructor requests write access only after
Construct has returned. The minimum length and content-type checks of
TypedArraySpeciesCreate follow the write check. A region result is
permitted to alias immutable storage for a read-only operation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Objects.TypedArrays.Immutable.Create
open Species (Arguments Ops)
open Outcome (after Then Follows)
variable {S : Type}

abbrev Locked (S : Type) := Heap S → Protection

def finish (ops : Ops S) (locked : Locked S) (access : Access) (k : Element) (args : Arguments)
    (v : Value) (h : Heap S) : Completion Witness :=
  match check (ops.slots h) (ops.load h) (locked h) access v with
  | .valid w => Species.check k args w
  | _ => .typeError

def create (ops : Ops S) (locked : Locked S) (access : Access) (k : Element)
    (args : Arguments) (ctor : ObjectId) (h : Heap S) :=
  after (ops.construct ctor args h) (fun v t => some (finish ops locked access k args v t,t))

def run (ops : Ops S) (locked : Locked S) (access : Access) (w : Witness)
    (args : Arguments) (h : Heap S) :=
  after (SpeciesConstructor.run ops.select h w.id)
    (create ops locked access w.view.element args)

def Created (ops : Ops S) (locked : Locked S) (access : Access) (k : Element)
    (args : Arguments) (ctor : ObjectId) (h : Heap S) :=
  Then (ops.construct ctor args h) (fun v t out => (finish ops locked access k args v t,t) = out)

def Produced (ops : Ops S) (locked : Locked S) (access : Access) (w : Witness)
    (args : Arguments) (h : Heap S) :=
  Follows (SpeciesConstructor.Selected ops.select h w.id)
    (Created ops locked access w.view.element args)

variable {ops : Ops S} {locked : Locked S} {access : Access} {k : Element}
  {args : Arguments} {ctor : ObjectId} {h u t : Heap S} {w : Witness}
  {v : Value} {i : ObjectId} {a : View}

theorem create_iff :
    create ops locked access k args ctor h = some out ↔
    Created ops locked access k args ctor h out :=
  Outcome.then_iff (fun _ _ => ⟨Option.some.inj,congrArg some⟩)

theorem run_iff :
    run ops locked access w args h = some out ↔ Produced ops locked access w args h out :=
  Outcome.after_iff (fun _ => SpeciesConstructor.run_iff) (fun _ _ => create_iff)

theorem unique (p : Produced ops locked access w args h x)
    (q : Produced ops locked access w args h y) : x = y :=
  Option.some.inj ((run_iff.mpr p).symm.trans (run_iff.mpr q))

theorem locked_result (slot : read (ops.slots t) v = some (i,a))
    (protectedData : locked t a.buffer = true) :
    finish ops locked .write k args v t = .typeError := by
  rw [finish,write_locked slot protectedData]

theorem locked_after (selected : SpeciesConstructor.Selected ops.select h w.id (.normal ctor,u))
    (returned : ops.construct ctor args u = some (.normal v,t))
    (slot : read (ops.slots t) v = some (i,a)) (protectedData : locked t a.buffer = true) :
    Produced ops locked .write w args h (.typeError,t) :=
  .normal selected (.normal returned (Prod.ext (locked_result slot protectedData) rfl))

theorem no_callback (result : Produced ops locked access w args h (.typeError,t))
    (next : Witness → Heap S → Option (Outcome S α)) :
    after (run ops locked access w args h) next = some (.typeError,t) := by
  rw [run_iff.mpr result];rfl

theorem read_only (ops : Ops S) (locked : Locked S) (k : Element) (args : Arguments)
    (v : Value) (t : Heap S) :
    finish ops locked .read k args v t = Species.finish ops k args v t := by
  have eq := read_agrees (ops.slots t) (ops.load t) (locked t) v
  unfold finish Species.finish
  cases c : check (ops.slots t) (ops.load t) (locked t) .read v <;>
    rw [c] at eq <;> first | cases eq | rw [← Option.some.inj eq]

end JsProof.Objects.TypedArrays.Immutable.Create
