import JSourceCallTreeChain

/-!
Locate a child in the final heap by counting calls in earlier operands.
The first formal receives only the first value. The arguments object
records the results of every operand, including the ignored suffix.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

variable {tail : List Code} {g : Package}

theorem children_append (n : Nat) (x : Flow.Val) (args more : List Code) :
    children n x (args ++ more) = children n x args ++ children (endArgs n args) x more := by
  induction args generalizing n with
  | nil => rfl
  | cons q args ih =>
    rw [List.cons_append,children,children,ih,cons_end,List.append_assoc]

theorem Evaluated.subtree
    (h : Evaluated cfg st cx n (.call p (args ++ q :: tail)) x after) :
    Recorded after.val (sites (endArgs (n+2) args) x q) := by
  intro a mem
  apply h.records
  rw [sites,children_append,children]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ mem))

theorem Evaluated.child
    (h : Evaluated cfg st cx n (.call p (args ++ .call g more :: tail)) x after) :
    Record after.val (callSite (endArgs (n+2) args) x g more) :=
  h.subtree _ (List.mem_append_right _ (.head _))

theorem Evaluated.at_position
    (h : Evaluated cfg st cx n (.call p (args ++ q :: tail)) x after) :
    Property.readOwn after.val (ArgObject.addr (endArgs (n+2) (args ++ q :: tail) + 1))
      (.string (ByteIndex.digits args.length)) = some (.fresh (value x q)) := by
  apply h.argument
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem Evaluated.counter_iff (a : Evaluated cfg st cx n q x after)
    (b : Evaluated cfg st cx n r x other) :
    after.val.atN 2 = other.val.atN 2 ↔ (terms q).length = (terms r).length := by
  rw [a.counter.counter,b.counter.counter,index_inj,endAt,endAt]
  omega

theorem Evaluated.extra (a : Evaluated cfg st cx n (.call p (q :: args)) x after)
    (b : Evaluated cfg st cx n (.call p [q]) x other) (runs : declarations args ≠ []) :
    value x (.call p (q :: args)) = value x (.call p [q]) ∧ after ≠ other := by
  refine ⟨rfl,?_⟩
  intro same
  have length := (a.counter_iff b).mp (congrArg (fun h : St => h.val.atN 2) same)
  simp only [terms,declarations,List.length_cons,List.length_append,List.length_nil,Nat.add_zero] at length
  exact runs (List.length_eq_zero_iff.mp (by omega))

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.children_append
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.subtree
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.child
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.at_position
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.counter_iff
#print axioms JsProof.JSCert.Source.CallTree.Evaluated.extra
