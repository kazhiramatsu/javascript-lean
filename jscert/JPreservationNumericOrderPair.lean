import JPreservationNumericOrder

/-!
For '<' both flags are false. The pair constraint is an equality of
typed calls, not a syntactic decomposition. First expose a clean pair
on the right, then invert the successful pair on the left.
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

def leftFirst (x y : Number) := F.sym42 (primitive x) (primitive y)

theorem no_swap (x y : Number) :
    leftFirst x y = choose (holds (Branch.bit false)) (leftFirst y x) (leftFirst x y) :=
  (ite_eq_right disabled).symm

theorem ordered {p q : E .t_prim}
    (eq : F.sym42 p q = choose (holds (Branch.bit false)) (leftFirst y x) (leftFirst x y)) :
    p = primitive x ∧ q = primitive y := by
  have code : (leftFirst x y).val = pair (num x) (num y) := node_eq r42 (both_ok (clean _) (clean _))
  have args := pair_args (unwrap r42
    ((congrArg Subtype.val (eq.trans (no_swap x y).symm)).trans code)).2
  exact ⟨Subtype.ext args.1,Subtype.ext args.2⟩

theorem as_primitive {p : E .t_prim} (h : (F.value_prim_1 p).val = num x) :
    p = primitive x :=
  Subtype.ext (Forced.primitive (p := p) (d := .number x) h)

theorem order_pair (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_inequality_op_2"
      [no,no,answer st.val (pair (num x) (num y))]) :
    out.val = normalOut st.val (flag (x.lt y)) := by
  cases at_expr_inequality_op_2 run code (quiet rfl) with
  | red_expr_inequality_op_2 _ dst _ a b p q w r swap neg order raw answer =>
    obtain ⟨sw,ne,reply⟩ := triple (unwrap r252 code).2
    obtain ⟨store,data⟩ := read_answer reply
    obtain ⟨left,right⟩ := pair_args (unwrap r42 data).2
    rw [show swap = Branch.bit false from Subtype.ext sw,as_primitive (p := a) left,
      as_primitive (p := b) right] at order
    obtain ⟨pp,qq⟩ := ordered (p := p) (q := q) (x := x) (y := y) order
    rw [pp,qq] at raw
    rw [show neg = Branch.bit false from Subtype.ext ne,raw] at answer
    rw [show dst = st from Subtype.ext store,answer]
    exact Forced.emit (v := .primitive (.flag (x.lt y))) state.clean (comparison_value x y)

theorem converted_order (state : StateOK st.val) (x y : Number) :
    (F.expr_inequality_op_2_3 (Branch.bit false) (Branch.bit false) (receipt st x y)).val =
      .node "expr_inequality_op_2" [no,no,answer st.val (pair (num x) (num y))] := by
  change op {} _ [no,no,(receipt st x y).val] = _
  rw [node_eq r252 (three_ok Catch.no_ok Catch.no_ok (receipt_ok state _ _)),returned state]

end JsProof.JSCert.Typed.Invariant.Numeric
