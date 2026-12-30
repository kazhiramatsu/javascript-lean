import ObjectTemporalTargetCreate

/-!
All eight Temporal constructors require NewTarget. Argument expression
evaluation has already taken place. If NewTarget is absent, neither
argument conversion nor a prototype read can run. The rejection keeps
the complete slot-bearing state until an error is materialized.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.NewRequired
open Values (Number Text)

variable {S A : Type}

abbrev Init (S A : Type) :=
  Family → ObjectId → List Value → World S → Option (Completion A × World S)

def invoke (family : Family) (newTarget : Option ObjectId) (args : List Value)
    (w : World S) (init : Init S A) : Option (Completion A × World S) :=
  match newTarget with
  | none => some (.typeError,w)
  | some target => init family target args w

def Stops (family : Family) (target : Option ObjectId) (args : List Value) (w : World S) :=
  ∀ (A : Type) (init : Init S A), invoke family target args w init = some (.typeError,w)

theorem stops_iff {f : Family} {target : Option ObjectId} {xs : List Value} {w : World S} :
    Stops f target xs w ↔ target = none := by
  constructor
  · intro h
    cases target with
    | none => rfl
    | some t =>
      have bad := h Unit (fun _ _ _ _ => none)
      cases bad
  · rintro rfl _ _
    rfl

theorem rejected (f : Family) (args : List Value) (w : World S) : Stops f none args w :=
  stops_iff.mpr rfl

theorem constructs (f : Family) (target : ObjectId) (args : List Value)
    (w : World S) (init : Init S A) :
    invoke f (some target) args w init = init f target args w := rfl

end JsProof.Objects.Temporal.NewRequired
