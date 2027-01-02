import JModelRelationOperator

/-!
Save the left value and thread the heap through the right expression.
The operator never starts after an abrupt operand. For a successful
second operand, the operator sees both values in the second heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.OperandOrder
open Test262 Test262.RelationOrder Objects
open Flow.Linear (Code machine insist insisting fetch fetching)
open Flow.ObjectEffect (next lift atomic chain)
open Flow.Effect (Implements)
variable {h s t u : RelationOrder.Store} {strict : Bool}
  {b : Binary} {l r v : RelationOrder.V} {a : Bool} {e : Caught}
  {p : RelationOrder.Program} {src : String}

def compare (b : Binary) : Expr Bool :=
  next (eval b.left) fun old => next (eval b.right) (operator b.op old)

theorem implements {b : Binary} :
    Implements machine (compare b) (fun h => binary h b) :=
  chain (eval_iff (x := b.left))
    (g := fun old s => Objects.Compound.chain (term s b.right)
      fun value t => operate t old value b.op)
    (fun old => chain (eval_iff (x := b.right))
      (g := fun value t => operate t old value b.op) (fun _ => operator_iff))

theorem compared {out : Objects.Completion Bool} :
    Flow.Runs machine (compare b) h out t ↔ Evaluated h b (out,t) :=
  (implements (b := b)).trans binary_iff

theorem left_stops {rhs : Term} {op : Operator} {x : Term}
    (left : Flow.Runs machine (eval x) h (.throwValue v) s) :
    Flow.Runs machine (compare ⟨x,op,rhs⟩) h (.throwValue v) s :=
  compared.mpr (.leftThrow (eval_iff.mp left))

theorem right_stops
    (left : Flow.Runs machine (eval b.left) h (.normal l) s)
    (right : Flow.Runs machine (eval b.right) s (.throwValue v) t) :
    Flow.Runs machine (compare b) h (.throwValue v) t :=
  compared.mpr (.rightThrow (eval_iff.mp left) (eval_iff.mp right))

theorem retained_value {out : Objects.Completion Bool}
    (left : Flow.Runs machine (eval b.left) h (.normal l) s)
    (right : Flow.Runs machine (eval b.right) s (.normal r) t) :
    Flow.Runs machine (compare b) h out u ↔
      Flow.Runs machine (operator b.op l r) t out u := by
  refine Iff.trans implements ?_
  dsimp only
  rw [retained (eval_iff.mp left) (eval_iff.mp right)]
  exact operator_iff.symm

theorem overwrite {name : String} {expr tail : Atom} {op : Operator}
    {out : Objects.Completion Bool}
    (global : root name = none) (allowed : localName name = true)
    (saved : RelationOrder.lookup h name = some l)
    (writeValue : Flow.Runs machine (single expr) h (.normal v) s)
    (present : (RelationOrder.lookup s name).isSome)
    (right : Flow.Runs machine (single tail) (RelationOrder.bind s name v) (.normal r) t) :
    Flow.Runs machine (compare ⟨.atom (.name name),op,.assign name expr tail⟩) h out u ↔
    Flow.Runs machine (operator op l r) t out u := by
  refine Iff.trans implements ?_
  dsimp only
  rw [RelationOrder.overwrite global allowed saved (Flow.Runs.action_iff.mp writeValue)
    present (Flow.Runs.action_iff.mp right)]
  exact operator_iff.symm

end JsProof.JSCert.Registered.OperandOrder
