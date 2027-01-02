import JModelYieldAssignmentLocate

/-!
Each nested IteratorClose receives the preceding completion and the exact post-cleanup heap. Abrupt completion does not bypass the rest of the stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldAssignment
open Test262 Destructuring
open BindingComposition (Code Exact machine atomStep atomic value chain next unavailable)
open Yielding (Slot Saved Pause Body Suspended)

open BindingComposition (Reply closed)
open Flow (Runs)

def unwind : List Cursor → Reply → Code Unit
  | [], prior => .done prior
  | it :: rest, prior =>
    (Flow.Plan.send (.finish it prior)).bind fun outcome => unwind rest outcome

def guarantee (stack : List Cursor) (a : Code Unit) : Code Unit :=
  a.bind (unwind stack)

theorem regardless {A B : Type} {plan : Code A} {model : Action A}
    {k : Except Error A → Code B} {g : Except Error A → Action B}
    (head : Exact machine plan model) (more : ∀ r, Exact machine (k r) (g r))
    {after : Action B} (rule : ∀ s, after.run s =
      (Option.bind (model.run s) fun outcome => (g outcome.1).run outcome.2)) :
    Exact machine (plan.bind k) after := by
  intro s out u
  rw [Runs.bind_iff,rule]
  constructor
  · rintro ⟨r,t,ran,next⟩
    rw [head.mp ran]
    exact (more _).mp next
  · cases hit : model.run s with
    | none => intro h; cases h
    | some pair =>
      obtain ⟨r,t⟩ := pair
      exact fun h => ⟨r,t,head.mpr hit,(more r).mpr h⟩

theorem unwind_exact (stack : List Cursor) (prior : Reply) :
    Exact machine (unwind stack prior) (Yielding.unwind stack prior) := by
  induction stack generalizing prior with
  | nil =>
    intro s r t
    rw [unwind,Runs.done_iff,Yielding.unwind]
    exact ⟨fun ⟨h,g⟩ => by cases h; cases g; rfl,
      fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons it rest ih =>
    rw [unwind]
    apply regardless (g := Yielding.unwind rest) (closed it prior) ih
    intro s
    rw [Yielding.unwind]
    dsimp only
    cases (settle it prior).run s <;> rfl

theorem guarantee_exact {c : Code Unit} {a : Action Unit} (stack : List Cursor)
    (ok : Exact machine c a) :
    Exact machine (guarantee stack c) (Yielding.within stack a) := by
  apply regardless (g := Yielding.unwind stack) ok (unwind_exact stack)
  intro s
  rw [Yielding.within]
  dsimp only
  cases a.run s <;> rfl

theorem closed_iff {stack : List Cursor} {s t : Destructuring.State} {prior r : Reply} :
    Runs machine (unwind stack prior) s r t ↔ Yielding.Closed stack s prior t r :=
  (unwind_exact stack prior).trans Yielding.unwind_iff

theorem priority {stack : List Cursor} {s t : Destructuring.State} {e : Destructuring.Error}
    {r : Reply} (h : Runs machine (unwind stack (.error e)) s r t) : r = .error e :=
  (closed_iff.mp h).prioritized

end JsProof.JSCert.Registered.YieldAssignment
