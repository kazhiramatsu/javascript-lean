import FlowPromiseFlowStop
import Test262PromiseFlowCache

/-!
Configure resolve once, then reuse the dispatch loop also used for
asynchronous observers. The synchronous wrapper stops on any failed
internal assertion. Pending seeds allocate without settling a slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

open AsyncPromiseDispatch (Argument Context Cursor Call)
open AsyncPromiseDispatchComposition (call call_eq outcome invoke)
open AsyncLedger (Step)

def value : Seed → Step Argument
  | .pending => .read fun w => AsyncLedger.alloc.bind fun _ => .done (.promise w.fresh)
  | .ready b n =>
    let v := AsyncPromiseDispatch.numberValue n
    AsyncPromiseDispatchComposition.promise (if b then .rejected v else .fulfilled v)

def seed (w : Ledger) (x : Seed) :=
  (allocate w x).map (fun p => (p.1,Argument.promise p.2))

theorem seeds : Flow.Linear.Collects value seed allocateAll := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro x w
    cases x with
    | pending => rfl
    | ready b n =>
      rw [value,AsyncPromiseDispatchComposition.promise_eq,seed,allocate]
      let v := AsyncPromiseDispatch.numberValue n
      cases AsyncPromiseDispatch.fresh w (if b then .rejected v else .fulfilled v) with
      | none => rfl
      | some p => cases p; rfl
  · intro s x xs
    rw [allocateAll,seed]
    cases allocate s x with
    | none => rfl
    | some p => cases p; rfl

def enroll (op : Comb) (getter : Bool) (args : List Argument) : Step (Context × Cursor) :=
  (call op (hook getter) .direct args).bind fun x =>
    match x.result with
    | .error _ => .blocked "a synchronous wrapper assertion failed"
    | .ok c => .done (x.context,c)

def enrolled (p : Context × Cursor) := (p,p.2.ledger)

theorem enroll_eq (op : Comb) (getter : Bool) (args : List Argument) (s : Ledger) :
    effect (enroll op getter args) s = (register op getter s args).map enrolled := by
  rw [enroll,Flow.Linear.sequence,call_eq,invoke,register]
  cases AsyncPromiseDispatch.cache (hook getter) .direct with
  | none => rfl
  | some selected =>
    dsimp only [Option.bind_eq_bind,Option.bind,context]
    let ctx := Context.mk op (hook getter) args selected
    cases AsyncPromiseDispatch.walk ctx (ctx.begin s) args with
    | none => rfl
    | some r => cases r <;> rfl

theorem enrolled_iff {op : Comb} {getter : Bool} {args : List Argument}
    {s : Ledger} {ctx : Context} {last : Cursor} :
    Flow.Runs machine (enroll op getter args) s (ctx,last) last.ledger ↔
      Sent op getter s args ctx last := by
  rw [Flow.Linear.runs_iff,enroll_eq,← register_iff]
  cases register op getter s args with
  | none => constructor <;> intro h <;> cases h
  | some p => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.PromiseFlowComposition
