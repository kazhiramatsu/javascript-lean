import Test262AsyncParamsCompletion
import Test262AsyncDelegatePlan

/-!
The success observer has no early rejection callback. The rejection
observer first checks the constructor and then the counter. If that
constructor check fails, the second handler calls $DONE(error) and
returns undefined, causing the final reaction to report again. A
double report is a failure regardless of its last value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams
open Async (Outcome unitResult undef)
open AsyncDelegate (Machine Command Step Tag rejectedAssertion)

inductive Listener where
  | success
  | failure (expected : Fault)

def listener : Observation → Option Listener
  | .resolve => some .success
  | .reject e => some (.failure e)
  | .throws _ => none

def Listener.accepts : Listener → Native → Bool
  | .success,.success _ => true
  | .failure x,.rejection y => decide (x = y)
  | _,_ => false

def Listener.describes : Listener → Native → Prop
  | .success,n => ∃ g, n = .success g
  | .failure e,n => n = .rejection e

theorem Listener.accepts_iff (l : Listener) (n : Native) :
    l.accepts n = true ↔ l.describes n := by
  cases l with
  | success =>
    cases n with
    | success g => exact ⟨fun _ => ⟨g,rfl⟩,fun _ => rfl⟩
    | rejection f =>
      constructor
      · intro impossible; cases impossible
      · rintro ⟨g,impossible⟩; cases impossible
  | failure f =>
    cases n with
    | success =>
      constructor
      · intro impossible; cases impossible
      · intro impossible; cases impossible
    | rejection actual =>
      rw [accepts,decide_eq_true_eq,describes]
      constructor <;> intro h <;> cases h <;> rfl

def register (n : Native) (l : Listener) : List Command :=
  [.alloc,.settle 0 n.outcome,.alloc,.on 0 .first,.alloc] ++
    match l with
    | .success => [.on 1 .report]
    | .failure _ => [.on 1 .second,.alloc,.on 2 .report]

def launch (n : Native) (l : Listener) : Option Machine := do
  let q ← AsyncEdge.issue {} (register n l)
  return ⟨none,q⟩

def assertionResult (passed : Bool) :=
  if passed then unitResult else rejectedAssertion

def firstReply (n : Native) (l : Listener) (count : Bool) : Outcome :=
  match l,n with
  | .success,.success _ => assertionResult count
  | .success,.rejection _ => n.outcome
  | .failure _,_ => assertionResult (l.accepts n)

def secondReply (r : Outcome) (count : Bool) : Outcome :=
  match r with
  | .fulfilled _ => assertionResult count
  | .rejected _ => unitResult

def plan (n : Native) (l : Listener) (count : Bool) : List Step :=
  let a := firstReply n l count
  let first : Step := ⟨.reaction (.first,n.outcome),[.settle 1 a]⟩
  match l with
  | .success => [first,⟨.reaction (.report,a),[.settle 2 unitResult]⟩]
  | .failure _ =>
    let b := secondReply a count
    [first,⟨.reaction (.second,a),[.settle 2 b]⟩,⟨.reaction (.report,b),[.settle 3 unitResult]⟩]

def notification (x : Step) : Option Async.Value :=
  match x.turn with
  | .reaction (.second,.rejected value) => some value
  | _ => x.notification

def receipts (n : Native) (l : Listener) (count : Bool) : List Outcome :=
  let first := firstReply n l count
  match l with
  | .success => [n.outcome,first,unitResult]
  | .failure _ => [n.outcome,first,secondReply first count,unitResult]

def deliveries (n : Native) (l : Listener) (count : Bool) :=
  (plan n l count).filterMap notification

theorem delivered_iff (n : Native) (l : Listener) (count : Bool) :
    deliveries n l count = [undef] ↔ l.describes n ∧ count = true := by
  rw [← l.accepts_iff]
  rcases n with (_ | ⟨(_|_)⟩) <;> rcases l with (_ | ⟨(_|_)⟩) <;> cases count
  all_goals first
    | exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩
    | constructor
      · intro h; cases h
      · intro h; exact False.elim (Bool.false_ne_true h.1)
    | constructor
      · intro h; cases h
      · intro h; exact False.elim (Bool.false_ne_true h.2)

theorem double_call (n : Native) (expected : Fault) (count : Bool)
    (wrong : n ≠ .rejection expected) :
    deliveries n (.failure expected) count = [.testError 18,undef] := by
  rcases n with (_ | ⟨(_|_)⟩) <;> cases expected <;> first | rfl | exact False.elim (wrong rfl)

end JsProof.Test262.AsyncParams
