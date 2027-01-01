import FlowClassOrdinarySuper
import FlowClassLinearFallback
import Test262ComputedHomeSuper

/-! Evaluate the super call against the current prototype. The callee
    sees the original receiver. It records the arguments and may update
    the cell read by a subsequent assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedHome.HomeFlow
open Values (Text Number Datum)
open Objects (ObjectId Key Object)
open Flow (Runs)
open Flow.Linear (machine expansion effect runs_iff effect_of_implements)
open Flow.Effect (Implements)
open ComputedAccess (fold Steps)

variable {h t : Store}

abbrev Command := Flow.Linear.Code Store
abbrev Reply := Objects.Completion V

def invalidCall : Command Reply :=
  .read fun s => .write {s with extra := {s.extra with valid := false}} (.done (.normal .undef))

theorem invalid_iff :
    Implements machine invalidCall (fun h => some (invalid h)) := by
  intro s out u
  rw [runs_iff]
  rfl

def invalidHooks : Flow.OrdinaryAccess.Dispatcher State Empty Empty := fun _ _ _ => invalidCall

theorem hooks_iff :
    Flow.OrdinaryAccess.Dispatches machine invalidHooks hooks.calls :=
  fun _ _ _ => invalid_iff

def parentBody (e : Event) (first : Text) : Parent → Option Nat → Command Reply
  | .constant suffix,none =>
    .read fun s => .write (record s e s.extra.cell) (.done (.normal (text suffix)))
  | .update sep,some n =>
    let result := first ++ sep ++ (Classes.WithComputed.Prim.natural n).string
    .read fun s => .write (record s e (some result)) (.done (.normal .undef))
  | _,_ => .blocked "unsupported parent arguments"

def invokeParent (home : ObjectId) (first : Text) (rhs : Option Nat) (fn self : V) :
    Command Reply :=
  match fn with
  | .object id =>
    .read fun s =>
    match Classes.lookup id s.extra.code with
    | some (.parent body) => parentBody (event home self id first rhs) first body rhs
    | _ => .blocked "missing parent method"
  | _ => .blocked "non-callable parent"

theorem parent_iff (home first rhs fn self) :
    Implements machine (invokeParent home first rhs fn self)
      (fun h => parent home first rhs h fn self) := by
  intro s out u
  rw [runs_iff]
  dsimp only
  unfold invokeParent parent
  cases fn with
  | object id =>
    rw [effect]
    dsimp only
    cases Classes.lookup id s.extra.code with
    | none => rfl
    | some code =>
      cases code with
      | parent body => cases body <;> cases rhs <;> rfl
      | entry => rfl
  | _ => rfl

def superCall (home : ObjectId) (self : V) (first : Text) (rhs : Option Nat) : Command Reply :=
  Flow.OrdinarySuper.call hooks invalidHooks home (.done (.normal self))
    (.done (.normal (text methodName))) (invokeParent home first rhs)

theorem dispatch_iff (home self first rhs) :
    Implements machine (superCall home self first rhs)
      (fun h => dispatch h home self first rhs) :=
  Flow.OrdinarySuper.call_iff (invoke := parent home first rhs) home hooks_iff
    (receiver := constant self) (index := constant (text methodName))
    (Implements.done _) (Implements.done _) (parent_iff home first rhs)

end JsProof.Test262.ComputedHome.HomeFlow
