import FlowStrictCallerHook

/-!
The wrapper never discards a child exception or changes the child's
continuation state. Assignments deliver the assigned value on normal
return. The projection to the old disjoint receiver records exactly
one call with the correct receiver and arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StrictCallerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key Heap ObjectId)
open Values (Text)
open GeneratorMeta (V key)
open FunctionAccess (Store Layout Log invoke realm readEvent receiver)
open StrictCaller (Operation Field Compiled Propagates)
variable {h t : Store} {k : Key} {literal : Bool} {op : Operation} {dynamic : Bool}
  {frames : List StrictCaller.Frame} {name : String} {p : StrictCaller.Program}
variable {child : Action} {reply : Reply} {field : Field}

def resumeAccess (k : Key) (literal : Bool) (op : Operation) (child : Action) : Action :=
  .read fun start =>
    (isolate (pack {} [] start) <|
      (install k literal op).bind fun _ => hook k child op).bind fun result =>
        .write result.2.extra.1 (.done result.1)

theorem resume_eq (k literal op child h) :
    effect (resumeAccess k literal op child) h =
      (effect child h).map fun r => (returned op r.1,r.2) := by
  rw [resumeAccess,effect,sequence,isolate_eq,resume,install_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [hook_eq]
  cases effect child h <;> rfl

theorem resume_iff :
    Trace (resumeAccess k literal op child) h .typeError t ↔
      Trace child h .typeError t := by
  rw [Trace,trace_iff,resume_eq,Trace,trace_iff]
  cases effect child h with
  | none => rfl
  | some pair =>
    obtain ⟨c,u⟩ := pair
    cases op <;> cases c <;> first | rfl | constructor <;> intro bad <;> cases bad

def projection (heap : Local) : Store := ⟨heap.nodes,heap.extra.2⟩

theorem projected (ok : Trace (resumeAccess k literal op child) h .typeError t) :
    Trace ((install k literal op).bind fun _ => hook k child op)
      (pack {} [] h) .typeError (finished k literal op t) ∧
    projection (home k literal op h) = StrictCaller.base k literal op ∧
    projection (finished k literal op t) = StrictCaller.after k literal op ∧
    StrictCaller.Dispatch k literal op := by
  refine ⟨?_,rfl,rfl,StrictCaller.dispatched ..⟩
  rw [Trace,trace_iff,resume,install_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [hook_eq,trace_iff.mp (resume_iff.mp ok)]
  cases op <;> rfl

theorem normal_setter (n : Nat) {x} (ok : Trace child h (.normal x) t) :
    Trace (resumeAccess k literal (.write n) child) h (.normal (Operation.value n)) t := by
  rw [Trace,trace_iff,resume_eq,trace_iff.mp ok];rfl

end JsProof.Test262.StrictCallerComposition
