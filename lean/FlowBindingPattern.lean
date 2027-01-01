import FlowBindingSteps

/-!
Decompose a destructuring pattern. A nested pattern is a real request
with a continuation. Elisions never ask for the skipped value. A step
failure bypasses the close handler, while a default initializer failure
enters it. Object rest receives all and only the keys already consumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingComposition
open Destructuring
open Flow (Runs)
open Flow.Effect (Implements)

variable {m : Engine} {n : Nat}

def descend (n : Nat) (p : Pattern) (v : Destructuring.Value) : Code Unit :=
  .send (.destructure n p v)

def fields (n : Nat) (v : Destructuring.Value) : List Pattern → List Key → Code Unit
  | [], _ => .done (.ok ())
  | [.rest target], seen =>
    next (atomStep (copyData v seen)) (descend n target)
  | .property p target :: ps, seen =>
    next (atomStep (keyOf p)) fun k =>
      next (atomStep (property v k)) fun item =>
        next (descend n target item) fun _ => fields n v ps (k :: seen)
  | _, _ => .blocked "unexpected object pattern"

def items (n : Nat) : List Pattern → Cursor → Code Unit
  | [], c => .send (.finish c (.ok ()))
  | [.rest target], c =>
    next (atomStep (restValues c)) fun vs =>
      next (atomStep (allocate (.array vs))) (descend n target)
  | .hole :: ps, c =>
    next (atomStep (readItem false c)) fun pair => items n ps pair.2
  | p :: ps, c =>
    next (atomStep (readItem true c)) fun pair =>
      protecting pair.2 (descend n p pair.1) (items n ps pair.2)

def pattern : Nat → Pattern → Destructuring.Value → Code Unit
  | 0, _, _ => .blocked "pattern budget"
  | _+1, .bind x, v => atomStep (initLocal x v)
  | n+1, .fallback p init, v =>
    next (atomStep (choose p init v)) (descend n p)
  | n+1, .array ps, v => next (atomStep (acquire v)) (items n ps)
  | n+1, .object ps, v =>
    match v with
    | .undef | .null => atomStep (failWith .typeError)
    | _ => fields n v ps []
  | _+1, _, _ => .blocked "unexpected pattern"

abbrev Nested (m : Engine) (n : Nat) :=
  ∀ p v, Exact m (descend n p v) (bindPattern n p v)

theorem fields_exact (inner : Nested m n) (v : Destructuring.Value) (ps : List Pattern) (seen : List Key) :
    Exact m (fields n v ps seen) (bindProperties (bindPattern n) v ps seen) := by
  induction ps generalizing seen with
  | nil => exact value ()
  | cons p ps ih =>
    cases p with
    | property k target =>
      rw [fields,bindProperties]
      exact chain (atomic _) fun _ => chain (atomic _) fun _ =>
        chain (inner _ _) fun _ => ih _
    | rest target =>
      cases ps with
      | nil =>
        rw [fields,bindProperties]
        exact chain (atomic _) (inner target)
      | cons => exact unavailable
    | _ => exact unavailable

theorem items_exact (inner : Nested m n) (closing : Closing m) (ps : List Pattern) (c : Cursor) :
    Exact m (items n ps c) (bindItems (bindPattern n) ps c) := by
  induction ps generalizing c with
  | nil => exact closing c (.ok ())
  | cons p ps ih =>
    cases p with
    | hole =>
      rw [items,bindItems]
      apply chain (atomic _)
      rintro ⟨_,_⟩
      exact ih _
    | rest target =>
      cases ps with
      | nil =>
        rw [items,bindItems]
        apply chain (atomic _)
        intro vs
        exact chain (atomic _) (inner target)
      | cons =>
        apply chain (atomic (readItem true c))
        rintro ⟨_,_⟩
        exact protect_exact _ closing (inner _ _) (ih _)
    | _ =>
      apply chain (atomic (readItem true c))
      rintro ⟨_,_⟩
      exact protect_exact _ closing (inner _ _) (ih _)

theorem layer (inner : Nested m n) (closing : Closing m) (p : Pattern) (v : Destructuring.Value) :
    Exact m (pattern (n+1) p v) (bindPattern (n+1) p v) := by
  cases p with
  | bind => exact atomic _
  | fallback q init =>
    rw [pattern,bindPattern]
    exact chain (atomic _) (inner _)
  | array ps =>
    rw [pattern,bindPattern]
    exact chain (atomic _) (items_exact inner closing ps)
  | object ps =>
    cases v <;> first | exact atomic _ | exact fields_exact inner _ _ _
  | _ => exact unavailable

end JsProof.Test262.BindingComposition
