import JPreservationNumericOrderResult
import JPreservationNumericAccess

/-!
Inversion of the three expression reductions before the operator itself.
The left operand finishes before the right starts, and the operation
sees both values in the state left by the right operand.
-/
namespace JsProof.JSCert.Typed.Invariant.Numeric
open Concrete Total Total.Heap Window Control Values
open Script.Global (Expression quiet quiet_normal)
open Local (Response Query)
open JsProof.JSCert.Source
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
  {s t l v w a b c : T} {x y z : Number}

open Local (Evaluation Target Write)
open Catch (quad four_ok)
variable {start mid post : St} {k : Opcode}

def combine (l : T) (k : Opcode) (w : T) := T.node "expr_binary_op" [l,k.raw,w]

theorem regular (k : Opcode) : holds (F.regular_binary_op_1 k.term) := by
  cases k <;> exact compute_eq r465 (single_ok (goodAtom _)) rfl

theorem no_lazy (k : Opcode) {tag : E .t_binary_op} {direction : E .t_bool}
    (raw : tag.val = k.raw) (seen : holds (F.lazy_op_2 tag direction)) : False := by
  change op {} "lazy_op" [tag.val,direction.val] = yes at seen
  rw [raw] at seen
  have impossible := (guard_bits (check :=
    (k.raw.tag == "binary_op_or" && direction.val == yes) ||
    (k.raw.tag == "binary_op_and" && direction.val == no)) r304 rfl seen).2
  cases k <;> cases impossible

theorem operation_response (computed : Response cfg mid cx (binary k x y) v)
    (step : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_binary_op_2" [k.raw,num x,answer mid.val (num y)]) :
    out.val = v := by
  cases at_expr_binary_op_2 step code (quiet rfl) with
  | red_expr_binary_op_2 _ current _ tag lhs rhs _ run =>
    obtain ⟨opEq,left,seen⟩ := triple (unwrap r224 code).2
    obtain ⟨state,right⟩ := read_answer seen
    rw [show current = mid from Subtype.ext state] at run
    apply computed.force run
    change op {} _ [tag.val,lhs.val,rhs.val] = _
    rw [opEq,left,right]
    exact node_eq r225 (three_ok k.source.clean (clean _) (clean _))

theorem operation_right (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) v)
    (step : Execution.Derives cfg (.expr start cx e out))
    (code : e.val = .node "expr_binary_op_1" [k.raw,answer st.val (num x),w]) :
    out.val = v := by
  cases at_expr_binary_op_1 step code (quiet rfl) with
  | red_expr_binary_op_1 _ current _ tag lhs _ reply _ read tail =>
    obtain ⟨opEq,seen,right⟩ := triple (unwrap r223 code).2
    obtain ⟨state,left⟩ := read_answer seen
    rw [show current = st from Subtype.ext state] at read tail
    have ready := rhs.force read right
    apply operation_response computed tail
    change op {} _ [tag.val,lhs.val,reply.val] = _
    rw [opEq,left,ready]
    exact node_eq r224 (three_ok k.source.clean (clean _) (answer_ok rhs.final
      (by rw [Value_asVal rhs.result]; exact rhs.result)))

theorem operation_force (lhs : Evaluation cfg start cx l st (num x))
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) v)
    (step : Execution.Derives cfg (.expr start cx e out))
    (code : e.val = combine l k w) : out.val = v := by
  cases at_expr_binary_op step code (quiet rfl) with
  | red_expr_binary_op_lazy _ _ tag bit _ _ _ _ bad =>
    exact False.elim (no_lazy k (tag := tag) (direction := bit) (triple (unwrap r222 code).2).2.1 bad)
  | red_expr_binary_op _ _ tag _ right reply _ _ read tail =>
    obtain ⟨first,opEq,input⟩ := triple (unwrap r222 code).2
    have ready := lhs.force read first
    apply operation_right rhs computed tail
    change op {} _ [tag.val,reply.val,right.val] = _
    rw [opEq,ready,input]
    exact node_eq r223 (three_ok k.source.clean (answer_ok lhs.final
      (by rw [Value_asVal lhs.result]; exact lhs.result)) rhs.source.clean)

end JsProof.JSCert.Typed.Invariant.Numeric
