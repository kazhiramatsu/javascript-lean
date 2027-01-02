import FlowGlobalConstructorBody
import FlowClassLinearClosed
import FlowConstructorCheckArguments

/-!
Evaluate argument expressions from left to right using the existing
constructor plan. The constructibility check happens afterwards.
Allocation exposes a fresh identity only if the body succeeds.
An unconstructible target still retains every argument allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

abbrev Construction := Code Nat (Objects.Completion ObjectId)

def arguments (args : Input) : Code Nat (List Actual) :=
  closed (ConstructorCheck.arguments args.expressions)

theorem arguments_iff :
    Trace (arguments args) n vs m ↔ Arguments n args.expressions vs m :=
  closed_trace.trans ConstructorCheck.arguments_trace

def fresh : Construction :=
  .read fun n => .write (n+1) (.done (.normal n))

def enter (k : Builtin) (vs : List Actual) : Construction :=
  if k.constructible then (body k vs).bind fun _ => fresh
  else .done .typeError

def evaluate (k : Builtin) (args : Input) : Construction :=
  (arguments args).bind (enter k)

theorem new_iff :
    Trace (evaluate k args) n out m ↔ EvaluateNew k args n out m := by
  rw [evaluate,bind_iff]
  constructor
  · rintro ⟨actual,next,params,ran⟩
    have given := arguments_iff.mp params
    cases valid : k.constructible with
    | false =>
      rw [enter,ite_eq_right (by rw [valid];decide),done_iff] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact .rejects given valid
    | true =>
      rw [enter,ite_eq_left valid,bind_iff] at ran
      obtain ⟨payload,t,done,allocated⟩ := ran
      obtain ⟨made,rfl⟩ := body_iff.mp done
      rw [Trace,trace_iff,fresh,effect,effect,effect,Option.some.injEq,Prod.mk.injEq] at allocated
      obtain ⟨rfl,rfl⟩ := allocated
      exact .constructs given valid made
  · intro ran
    cases ran with
    | rejects given invalid =>
      refine ⟨_,_,arguments_iff.mpr given,?_⟩
      rw [enter,ite_eq_right (by rw [invalid];decide)]
      exact done_iff.mpr ⟨rfl,rfl⟩
    | constructs given valid made =>
      refine ⟨_,_,arguments_iff.mpr given,?_⟩
      rw [enter,ite_eq_left valid,bind_iff]
      exact ⟨_,_,body_iff.mpr ⟨made,rfl⟩,trace_iff.mpr rfl⟩

theorem rejected_after_array (n) :
    Trace (evaluate .functionOnly .array) n .typeError (n+1) :=
  new_iff.mpr (GlobalConstructor.rejected_after_array n)

theorem after_new {A : Type} {tail : Objects.Completion ObjectId → Code Nat A} {v : A} :
    Trace ((evaluate k args).bind tail) n v m ↔
      ∃ out next, EvaluateNew k args n out next ∧ Trace (tail out) next v m := by
  rw [bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr new_iff Iff.rfl

end JsProof.Test262.GlobalConstructorComposition
