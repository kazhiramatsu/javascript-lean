import JModelYieldAssignmentClose

/-!
A failed property key conversion closes the pending iterator without reading the delayed slot. A successful conversion reads the slot before putting its value through the stored reference.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open BindingComposition (Reply)
open AssignmentComposition (deliver deliver_exact pattern pattern_exact)

def keyAction (d : Bool) (x : Destructuring.Value) (slot : Slot) :
    Except Destructuring.Error Destructuring.Key → Action Unit
  | .error e => Yielding.unwind slot.pending (.error e)
  | .ok k => do
    let (v,more) ← slot.read
    Yielding.within more (Write.put v (.member x k d))

def afterKey (d : Bool) (x : Destructuring.Value) (slot : Slot) :
    Except Destructuring.Error Destructuring.Key → Code Unit
  | .error e => unwind slot.pending (.error e)
  | .ok k => next (read slot) fun pair =>
      guarantee pair.2 (atomStep (Write.put pair.1 (.member x k d)))

theorem after_exact (d : Bool) (x : Destructuring.Value) (slot : Slot) (k) :
    Exact machine (afterKey d x slot k) (keyAction d x slot k) := by
  cases k with
  | error => apply unwind_exact
  | ok =>
    apply chain (read_exact _)
    rintro ⟨v,more⟩
    apply guarantee_exact
    apply atomic

def finishKey (d : Bool) (x : Destructuring.Value) (slot : Slot) (v : Destructuring.Value) :
    Code Unit :=
  (atomStep (convertedKey v)).bind (afterKey d x slot)

theorem finish_exact (d : Bool) (x : Destructuring.Value) (slot : Slot) (v : Destructuring.Value) :
    Exact machine (finishKey d x slot v) (Yielding.completeKey d x slot v) := by
  apply regardless (g := keyAction d x slot) (atomic (convertedKey v)) (after_exact d x slot)
  intro s
  rw [Yielding.completeKey]
  dsimp only
  cases (convertedKey v).run s with
  | none => rfl
  | some pair =>
    obtain ⟨r,t⟩ := pair
    cases r <;> rfl

def continueAt (d : Bool) (saved : Pause) (v : Destructuring.Value) : Code Unit :=
  guarantee saved.enclosing <| match saved.saved with
    | .property x slot => finishKey d x slot v
    | .defaultValue dest => deliver (pattern d 24) v dest

theorem continue_exact (d : Bool) (saved : Pause) (v : Destructuring.Value) :
    Exact machine (continueAt d saved v) (Yielding.continueWith d saved v) := by
  unfold continueAt Yielding.continueWith
  apply guarantee_exact
  cases saved.saved with
  | property => apply finish_exact
  | defaultValue => apply deliver_exact (pattern_exact d 24)

def leave (saved : Pause) (v : Destructuring.Value) : Code Destructuring.Value :=
  next (unwind saved.active (.ok ())) fun _ => .done (.ok v)

theorem leave_exact (saved : Pause) (v : Destructuring.Value) :
    Exact machine (leave saved v) (Yielding.returning saved v) :=
  chain (unwind_exact _ _) fun _ => value _

theorem return_iff {saved : Pause} {v y : Destructuring.Value} {s t : Destructuring.State} :
    Flow.Runs machine (leave saved v) s (.ok y) t ↔
    Yielding.Closed saved.active s (.ok ()) t (.ok ()) ∧ y = v :=
  (leave_exact saved v).trans Yielding.returning_iff

end JsProof.JSCert.Registered.YieldAssignment
