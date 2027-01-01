import FlowClassReflectOrdinary

/-! The throwing proxy fragment. Resolve the trap on the handler before
    preparing arguments. Allocate the descriptor for defineProperty
    before entering the trap. Normal returns are outside this fragment
    because their invariants depend on the internal method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Flow.Reflected
open Objects (Heap Key ObjectId SymbolId Calls Outcome)
open Objects.Reflection (Action Method Ops)
open Effect (Implements)
open ObjectEffect (Code next chain)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}

open Objects.Reflection
variable {fire trap : Dispatcher S Q R} {call : Calls S} {enter : Trap.Invoke S}

def Invokes (sys : System (Heap S) Q R) (trap : Dispatcher S Q R) (enter : Trap.Invoke S) : Prop :=
  ∀ f receiver args, Implements sys (trap f receiver args) (fun s => enter s f receiver args)

def enterTrap (trap : Dispatcher S Q R) (f handler : ObjectId) (xs : List Objects.Value) :
    Code S Q R Objects.Value :=
  next (trap f (.object handler) xs) fun _ =>
    .blocked "normal trap return needs method-specific validation"

theorem enter_iff (ok : Invokes sys trap enter) (f handler xs) :
    Implements sys (enterTrap trap f handler xs)
      (fun s => Outcome.after (enter s f (.object handler) xs) (fun _ _ => none)) :=
  chain (ok f (.object handler) xs) (fun _ => Implements.blocked _)

def invokeTrap (root : ObjectId) (trap : Dispatcher S Q R) (target handler : ObjectId)
    (a : Action) : Objects.Value → Code S Q R Objects.Value
  | .object f =>
    .read fun s =>
    let (xs,t) := Trap.arguments root target s a
    .write t (enterTrap trap f handler xs)
  | _ => .blocked "missing trap"

theorem invoke_iff (ok : Invokes sys trap enter) (root target handler a v) :
    Implements sys (invokeTrap root trap target handler a v)
      (Trap.invoke root enter target handler a v) := by
  cases v with
  | object f =>
    intro s out t
    rw [invokeTrap,Runs.read_iff,Runs.write_iff]
    exact enter_iff ok ..
  | _ => exact Implements.blocked _

def trapped (root : ObjectId) (fire trap : Dispatcher S Q R) (target handler : ObjectId)
    (a : Action) : Code S Q R Objects.Value :=
  .read fun s =>
    next (OrdinaryAccess.get fire handler (Trap.event a.method) (.object handler) s.nodes.length)
      (invokeTrap root trap target handler a)

theorem trapped_iff (getters : Dispatches sys fire call) (ok : Invokes sys trap enter)
    (root target handler a) :
    Implements sys (trapped root fire trap target handler a)
      (fun s => Trap.run root call enter s target handler a) := by
  intro s out t
  rw [trapped,Runs.read_iff]
  exact chain (OrdinaryAccess.get_iff getters ..) (invoke_iff ok root target handler a)

theorem abrupt (getters : Dispatches sys fire call) (ok : Invokes sys trap enter)
    {root target handler a s v t} :
    ¬ Runs sys (trapped root fire trap target handler a) s (.normal v) t := by
  intro ran
  have observed := (trapped_iff getters ok ..).mp ran
  exact Trap.no_normal (Trap.run_iff.mp observed)

end JsProof.Flow.Reflected
