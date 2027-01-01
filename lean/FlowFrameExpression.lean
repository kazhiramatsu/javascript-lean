import FlowFrameCall
import Test262Frame

/-! Expressions interleave reads, allocations and method calls. The
receiver and key of a write are evaluated before its right-hand side. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FrameComposition
open FrameScripts hiding Flow Runs
open Flow.Linear (Code effect sequence fetch insist require lookup_eq continue_eq)
open Objects.ArrayCallback (Invocation Event boolean truth)
open Flow.Linear (ask ask_eq)
open Flow.Callback.Entry (Account Change includeHeap)
open Flow.Linear (store store_read store_write store_require store_lookup)
open Objects (ObjectId Key)

def expression (strict : Bool) (fs : Table) : FrameScripts.Expr → MachineCode V
  | .input value => includeHeap (input value)
  | .instanceOf value p =>
    (includeHeap (input value)).bind fun x =>
      includeHeap (.read fun h => fetch (instanceOf h p x) fun yes => .done (boolean yes))
  | .call c => (invoke strict fs c).bind fun
    | .normal v => .done v
    | _ => .blocked "unexpected abrupt callback"

theorem expression_exact (strict : Bool) (fs : Table) (h : Realm) (expr : FrameScripts.Expr) :
    Account (run strict) h (expression strict fs expr) (expr.eval strict fs h) := by
  cases expr with
  | input => exact Account.localStep (input_eq _ _)
  | instanceOf =>
    rw [expression,FrameScripts.Expr.eval]
    apply Account.bind (Account.localStep (input_eq _ _))
    intro x t
    apply Account.localStep
    rw [effect]
    apply lookup_eq; intro; rfl
  | call =>
    rw [expression,FrameScripts.Expr.eval]
    apply Account.bind (invoke_exact _ _ _ _)
    intro result t
    cases result with
    | normal => exact Account.pure
    | _ => exact Account.blocked _

theorem expression_iff {strict : Bool} {fs : Table} {h t : Realm}
    {expr : FrameScripts.Expr} {v : V} (log : List Event) :
    (∃ seen, Flow.Runs (Flow.Callback.Entry.machine (run strict))
      (expression strict fs expr) ⟨h,log⟩ v ⟨t,seen⟩) ↔ Computes strict fs h expr v t :=
  (expression_exact _ _ _ _ log _ _).trans (expr_iff ..)

def change (i : ObjectId) (k : Key) (v : V) : Code Realm Unit :=
  .read fun h => require (initial.nodes.length ≤ i) <|
    let next := fetch (SearchScripts.write (project h) i k v) fun t => .write (merge h t) (.done ())
    if k = Objects.Assign.lengthKey ∧ ArrayScripts.isArray (project h) i then
      match v with
      | .primitive (.number _) => next
      | _ => .blocked "array length"
    else next

theorem change_eq (h : Realm) (i : ObjectId) (k : Key) (v : V) :
    store (change i k v) h = FrameScripts.write h i k v := by
  rw [change,store_read,store_require]
  unfold FrameScripts.write
  apply continue_eq; intro
  dsimp only
  have update (x : V) :
      store (fetch (SearchScripts.write (project h) i k x) fun t =>
        .write (merge h t) (.done ())) h =
      (do let t ← SearchScripts.write (project h) i k x; return merge h t) := by
    apply store_lookup; intro; rfl
  by_cases length : k = Objects.Assign.lengthKey ∧ ArrayScripts.isArray (project h) i
  · rw [ite_eq_left length,ite_eq_left length]
    cases v with
    | primitive d =>
      cases d with
      | number => exact update _
      | _ => rfl
    | _ => rfl
  · rw [ite_eq_right length,ite_eq_right length]
    exact update _

end JsProof.Test262.FrameComposition
