import JModelIteratorReturn
import FlowClassIteratorPadding
import FlowKeyedConstructionTick
import ObjectIteratorWrapper

/-!
Wrapper methods distinguish a cached next function from a new return lookup. Only absence of return allocates a completed result, with no unrelated cells.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorWrapper
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence)
variable {S : Type}

open Iteration.Helper (Request)
abbrev V := Objects.Value

def finish (root : ObjectId) : IteratorReturn.Returned → Code (Heap S) IteratorReturn.Result
  | .normal none =>
    (Flow.ResultAllocation.make {} root .undef true).bind fun i => .done (.normal (.object i))
  | .normal (some v) => .done (.normal v)
  | .typeError => .done .typeError
  | .throwValue e => .done (.throwValue e)

theorem finish_eq (root : ObjectId) (r : IteratorReturn.Returned) (h : Heap S) :
    effect (finish root r) h = some (Iteration.From.finish root (r,h)) := by
  cases r with
  | normal x =>
    cases x with
    | some v => rfl
    | none =>
      have computed := Flow.Linear.runs_iff.mp (Flow.ResultAllocation.exact_iff.mpr
        (show IteratorResult.create h root .undef true =
          ((IteratorResult.create h root .undef true).1,(IteratorResult.create h root .undef true).2) from rfl))
      rw [finish,sequence,computed]
      rfl
  | _ => rfl

def invoke (ops : Hooks S) (root : ObjectId) :
    Option Record → Request → Code (Heap S) IteratorReturn.Result
  | none,_ => .done .typeError
  | some r,.next => KeyedConstruction.call ops r.iterator [] r.method
  | some r,.leave => (IteratorReturn.invoke ops r.iterator).bind (finish root)

theorem invoke_eq (ops : Hooks S) (root : ObjectId) (slot : Option Record) (q : Request)
    (h : Heap S) :
    effect (invoke ops root slot q) h = Iteration.From.apply ops root h slot q := by
  cases slot with
  | none => rfl
  | some r =>
    cases q with
    | next => exact KeyedConstruction.call_eq _ _ _ _ _
    | leave =>
      rw [invoke,sequence,IteratorReturn.invoke_eq,Iteration.From.apply]
      cases Objects.get ops.call h r.iterator Assignment.Closing.returnKey (.object r.iterator) h.nodes.length with
      | none => rfl
      | some got => exact finish_eq _ _ _

theorem invoke_iff {ops : Hooks S} {root : ObjectId} {slot : Option Record} {q : Request}
    {h t : Heap S} {r : IteratorReturn.Result} :
    Ends (invoke ops root slot q) h r t ↔ Iteration.From.Applied ops root h slot q (r,t) := by
  rw [relation,Flow.Linear.runs_iff,invoke_eq,Iteration.From.apply_iff]

theorem wrong_receiver (ops : Hooks S) (root : ObjectId) (q : Request) (h : Heap S) :
    Ends (invoke ops root none q) h .typeError h := relation.mpr .done

end JsProof.JSCert.Registered.IteratorWrapper
