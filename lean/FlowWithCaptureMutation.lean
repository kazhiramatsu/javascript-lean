import FlowWithCaptureClosure
import Test262WithCaptureMutation

/-!
The declaration first resolves its destination and only then deletes
that property. The sloppy write recreates it on the original object.
The strict write against the same intermediate heap is a throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithCaptureComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Completion)
open WithCapture (Memory Store State Chain Record Action ctx make data variableSlot)
open GeneratorMeta (V key num flag)
open WithEval (globalScope environment)
open ReturnFlowComposition (follow follow_eq invoke invoke_eq)
variable {A B : Type} {s t u : State} {h g : Store} {v : V} {op : Action}

open WithCapture (objectState deletedState changes)
open TryFlowComposition (protect protect_eq)

def removeLink : Right := fun rs =>
  (WithEvalComposition.load (ctx "obj") rs globalScope).bind fun
  | .object i => WithEvalComposition.remove i "test262id"
  | _ => .blocked "unexpected delete base"

theorem remove_eq : Side removeLink WithCapture.removeLink := by
  intro rs h
  rw [removeLink,sequence,WithEvalComposition.load_eq,WithCapture.removeLink]
  apply continue_eq;rintro ⟨x,t⟩
  cases x with
  | object i =>
    dsimp only
    rw [WithEvalComposition.remove_eq]
    apply continue_eq;rintro ⟨out,u⟩;cases out <;> rfl
  | _ => rfl

def reassign := under (.object 1) (write "test262id" environment removeLink true)

theorem reassign_eq (s) : effect reassign s = WithCapture.reassign s :=
  under_eq (write_eq remove_eq "test262id" environment true) (.object 1) s

theorem deletion (old) :
    Trace (removeLink [environment,globalScope]) (objectState old).heap
      (flag true) deletedState.heap ∧
    Trace reassign (objectState old) (.normal (some .undef)) (objectState (flag true)) ∧
    Trace (WithEvalComposition.put (WithEval.context Memory "test262id" true) environment
      (flag true)) deletedState.heap (.throwValue WithCapture.referenceError) deletedState.heap :=
  ⟨trace_iff.mpr ((remove_eq _ _).trans (WithCapture.deleted old)),
    trace_iff.mpr ((reassign_eq _).trans (WithCapture.reassign_after_delete old).1),
    trace_iff.mpr ((WithEvalComposition.put_eq ..).trans WithCapture.strict_deleted)⟩

def simple (name : String) (owner : Record) (v : V) (declare : Bool := false) :=
  write name owner (constant v) declare

theorem simple_eq (name owner v declare s) :
    effect (simple name owner v declare) s =
      WithCapture.write name owner (WithCapture.constant v) declare s :=
  write_eq (constant_eq v) name owner declare s

def raise (v : V) : Block := .done (.thrown v)

theorem raise_eq (v s) : effect (raise v) s = TryFlow.raise v s := rfl

def throwing (next payload : V) (tail : Block) :=
  under (.object 1) (follow (simple "a" environment next) (follow (raise payload) tail))

theorem throwing_eq {tail : Block} (law : ∀ s, effect tail s = op s) (next payload s) :
    effect (throwing next payload tail) s = WithCapture.throwAfter next payload op s :=
  under_eq (follow_eq (simple_eq "a" environment next false) (follow_eq (raise_eq payload) law))
    (.object 1) s

theorem interrupted (before old next payload) (tail : Block) :
    Trace (throwing next payload tail) (changes before old) (.thrown payload) (changes before next) :=
  trace_iff.mpr ((throwing_eq (tail := tail) (op := effect tail) (fun _ => rfl) next payload _).trans
    (WithCapture.interrupted ..))

def caught (next payload skipped : V) :=
  protect .undef (throwing next payload (simple "a" environment skipped))
    (some fun _ => .done (.normal none)) none

theorem caught_eq (next payload skipped s) :
    effect (caught next payload skipped) s = WithCapture.caught next payload skipped s := by
  rw [caught,WithCapture.caught]
  apply protect_eq (throwing_eq (simple_eq "a" environment skipped false) next payload)
  · exact fun _ _ => rfl
  · trivial

end JsProof.Test262.WithCaptureComposition
