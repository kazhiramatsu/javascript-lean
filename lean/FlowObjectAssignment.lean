import FlowObjectEffect
import ObjectAssignment

/-!
Simple assignment with a pluggable reference, right-hand side, and
PutValue. A second assignment may be supplied as the right-hand side.
Hold on to the original reference and use the identifier hint only for
an anonymous function definition. PutValue can fail or change the heap,
but a normal assignment returns exactly the right-hand value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectEffect
open Objects
open Effect (Implements)
open Values (Text)

variable {S Q R A : Type} {sys : System (Objects.Heap S) Q R}

def assign (resolve : Code S Q R A) (name : A → Option Text)
    (rhs : Option Text → Code S Q R Objects.Value) (write : A → Objects.Value → Code S Q R Unit) :
    Code S Q R Objects.Value :=
  next resolve fun ref =>
    next (rhs (name ref)) fun v =>
      next (write ref v) fun _ => .done (.normal v)

theorem assignment {a : Assignment.Actions S A} {resolve : Code S Q R A}
    {rhs : Option Text → Code S Q R Objects.Value} {write : A → Objects.Value → Code S Q R Unit}
    (left : Implements sys resolve a.resolve)
    (right : ∀ hint, Implements sys (rhs hint) (fun h => a.rhs h hint))
    (put : ∀ ref v, Implements sys (write ref v) (fun h => a.write h ref v)) :
    Implements sys (assign resolve (Assignment.name a) rhs write) (Assignment.run a) := by
  unfold assign Assignment.run
  apply chain left
  intro ref
  apply chain (right _)
  intro v
  apply chain (put _ _)
  intro _
  exact Implements.done _

def store (a : Assignment.Actions S A) (rhs : Option Text → Code S Q R Objects.Value) :
    Code S Q R Objects.Value :=
  assign (lift a.resolve) (Assignment.name a) rhs
    (fun ref v => lift fun h => a.write h ref v)

theorem stored {a : Assignment.Actions S A} {rhs : Option Text → Code S Q R Objects.Value}
    (right : ∀ name, Implements sys (rhs name) (fun h => a.rhs h name)) :
    Implements sys (store a rhs) (Assignment.run a) :=
  assignment (atomic _) right (fun _ _ => atomic _)

theorem assignment_iff {a : Assignment.Actions S A} {rhs : Option Text → Code S Q R Objects.Value}
    {h t : Objects.Heap S} {v : Objects.Completion Objects.Value}
    (right : ∀ name, Implements sys (rhs name) (fun h => a.rhs h name)) :
    Runs sys (store a rhs) h v t ↔ Assignment.Executes a h (v,t) :=
  (stored right).trans Assignment.run_iff

end JsProof.Flow.ObjectEffect
