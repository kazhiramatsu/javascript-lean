import FlowClassSuperDispatch
import SuperCallClosed

/-! Lift argument and parent programs through the same constructor frame.
    The target of allocation is the derived class even though parent
    code runs, and the call count includes a parent which throws. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Constructor
open SuperCall (Ops Exit Stage)
open Linear (Cell Code emit effect machine runs_iff sequence)

variable {S X E C A V : Type}
open SuperCall (Closed Frame Instance Class)

def store : Cell (Frame S × X) (S × X) where
  get w := (w.1.store,w.2)
  put w p := ({w.1 with store := p.1},p.2)
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

variable {spec : Closed S E A} {arguments : Command S X E A}
    {parent : A → Command S X E Unit}

def Parent (spec : Closed S E A) (parent : A → Command S X E Unit) :=
  ∀ args, Models (parent args) (fun s => spec.parent s args)

def construct (spec : Closed S E A) (parent : A → Command S X E Unit) (id : Nat)
    (fn : Class) (args : A) (target : Class) : Command (Frame S) X E Instance :=
  match fn with
  | .child => .done (.error spec.typeError)
  | .parent =>
    (store.embed (parent args)).bind fun result =>
      .read fun w => .write ({w.1 with calls := w.1.calls + 1},w.2)
        (.done (match result with
          | .ok () => .ok ⟨target,id⟩
          | .error e => .error e))

theorem arguments_model (ok : Models arguments spec.arguments) (id : Nat) :
    Models (store.embed arguments) (spec.ops id).arguments := by
  intro f x
  rw [Cell.embedded]
  change Option.map _ (effect arguments (f.store,x)) = _
  rw [ok]
  rfl

theorem parent_model (ok : Parent spec parent) (id : Nat) :
    Constructs (spec.ops id) (construct spec parent id) := by
  intro fn args target f x
  cases fn with
  | child => rfl
  | parent =>
    rw [construct,sequence,Cell.embedded]
    dsimp only [store]
    rw [ok args]
    dsimp only [Closed.ops]
    rfl

def closed (spec : Closed S E A) (arguments : Command S X E A)
    (parent : A → Command S X E Unit) (id : Nat) : Program (Frame S) X E Instance :=
  call (spec.ops id) (store.embed arguments) (construct spec parent id) .child

theorem closed_iff (args : Models arguments spec.arguments) (body : Parent spec parent)
    {s n x out} :
    Trace (closed spec arguments parent n) (SuperCall.start s) x out ↔ spec.Runs s n out :=
  call_iff (arguments_model (spec := spec) args n) (parent_model body n)

theorem stopped_before_parent (args : Models arguments spec.arguments)
    (body : Parent spec parent) {s t e} (bad : spec.arguments s = (.error e,t)) (n : Nat) (x : X) :
    Trace (closed spec arguments parent n) (SuperCall.start s) x
      (.stopped .arguments e,SuperCall.start t) :=
  (closed_iff args body).mpr (SuperCall.Closed.arguments_error bad n)

theorem initialized (args : Models arguments spec.arguments) (body : Parent spec parent)
    {s t u a} (ready : spec.arguments s = (.ok a,t)) (ran : spec.parent t a = (.ok (),u))
    (n : Nat) (x : X) :
    Trace (closed spec arguments parent n) (SuperCall.start s) x (SuperCall.returned u n) :=
  (closed_iff args body).mpr (SuperCall.Closed.success ready ran n)

end JsProof.Flow.Constructor
