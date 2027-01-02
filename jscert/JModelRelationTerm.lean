import Test262RelationOrder
import FlowClassLinearGuard
import FlowObjectEffect

/-!
A comma assignment observes the binding after the first expression.
On a strict unbound reference, allocate the error and suppress the
tail. A loose assignment instead makes the new binding visible.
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

abbrev Expr (A : Type) := Code RelationOrder.Store (Objects.Completion A)

def single (x : Atom) : Expr RelationOrder.V := lift fun h => atom h x

def assign (id : String) (tail : Atom) (v : RelationOrder.V) : Expr RelationOrder.V :=
  .read fun s =>
    if s.extra.sloppy || (RelationOrder.lookup s id).isSome then
      .write (RelationOrder.bind s id v) (single tail)
    else .write (throwing s 17).2 (.done (throwing s 17).1)

def eval : Term → Expr RelationOrder.V
  | .atom x => single x
  | .assign id head tail => next (single head) (assign id tail)

def assigned (id : String) (tail : Atom) (v : RelationOrder.V) (s : RelationOrder.Store) :=
  if s.extra.sloppy || (RelationOrder.lookup s id).isSome then atom (RelationOrder.bind s id v) tail
  else some (throwing s 17)

theorem assign_iff {id : String} {tail : Atom} :
    Implements machine (assign id tail v) (assigned id tail v) := by
  intro s res t
  rw [assign,Flow.Runs.read_iff,assigned]
  split
  · rw [Flow.Runs.write_iff,single]; exact atomic _
  · rw [Flow.Runs.write_iff,Flow.Runs.done_iff,Option.some.injEq,Prod.mk.injEq]

theorem eval_iff {x : Term} : Implements machine (eval x) (fun h => term h x) := by
  cases x with
  | atom x => exact atomic (fun h => atom h x)
  | assign id head tail =>
    exact chain (atomic (fun h => atom h head)) (g := assigned id tail) (fun _ => assign_iff)

theorem extend {id : String} {tail : Atom}
    (permitted : h.extra.sloppy || (RelationOrder.lookup h id).isSome) :
    Flow.Runs machine (assign id tail v) h (.normal r) t ↔
      RelationOrder.lookup (RelationOrder.bind h id v) id = some v ∧
      Flow.Runs machine (single tail) (RelationOrder.bind h id v) (.normal r) t := by
  rw [assign,Flow.Runs.read_iff,ite_eq_left permitted,Flow.Runs.write_iff,
    and_iff_right (RelationOrder.binding h id v)]

end JsProof.JSCert.Registered.OperandOrder
