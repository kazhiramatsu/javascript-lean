import JPreservationNumericOrderPair

/-!
Existence and uniqueness for all numeric less-than continuations.
The two ToPrimitive requests are forced in order before comparison.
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

theorem order_inputs (state : StateOK st.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_inequality_op_1" [no,no,num x,num y]) :
    out.val = normalOut st.val (flag (x.lt y)) := by
  cases at_expr_inequality_op_1 run code (quiet rfl) with
  | red_expr_inequality_op_1 _ _ a b swap neg r _ step tail =>
    obtain ⟨sw,ne,left,right⟩ := Catch.quad (unwrap r251 code).2
    rw [show a = value x from Subtype.ext left,show b = value y from Subtype.ext right] at step
    have eq := (primitives_exact cfg cx state x y r).mp step
    rw [show swap = Branch.bit false from Subtype.ext sw,show neg = Branch.bit false from
      Subtype.ext ne,eq] at tail
    exact order_pair state tail (converted_order state x y)

theorem order_code (x y : Number) :
    (F.expr_inequality_op_1_4 (Branch.bit false) (Branch.bit false) (value x) (value y)).val =
      .node "expr_inequality_op_1" [no,no,num x,num y] :=
  node_eq r251 (Catch.four_ok Catch.no_ok Catch.no_ok (clean _) (clean _))

theorem order_flag : holds (F.inequality_op_3 Opcode.lt.term (Branch.bit false) (Branch.bit false)) :=
  compute_eq (k := "inequality_op") (xs := [Opcode.lt.raw,no,no]) r297
    (three_ok Opcode.lt.source.clean Catch.no_ok Catch.no_ok) rfl

theorem order_run (cfg : Input) (cx : Ctx) (state : StateOK st.val) (x y : Number) :
    Execution.Derives cfg (.expr st cx (F.expr_binary_op_3_3 Opcode.lt.term (value x) (value y))
      (F.out_ter_2 st (booleanResult (compared x y)))) := by
  refine .red_expr_inequality_op _ _ _ _ _ _ _ _ order_flag
    (.red_expr_inequality_op_1 _ _ _ _ _ _ (receipt st x y) _
      ((primitives_exact cfg cx state x y _).mpr rfl) ?_)
  have a : F.value_prim_1 (primitive x) = value x := Subtype.ext (value_eq x)
  have b : F.value_prim_1 (primitive y) = value y := Subtype.ext (value_eq y)
  rw [receipt,← a,← b]
  exact .red_expr_inequality_op_2 _ _ _ _ _ _ _ _ _ _ _ (no_swap x y) rfl rfl

theorem less (state : StateOK st.val) (x y : Number) :
    Response cfg st cx (binary .lt x y) (normalOut st.val (flag (x.lt y))) := by
  constructor
  · exact ⟨_,_,binary_eq .lt x y,
      Forced.emit (v := .primitive (.flag (x.lt y))) state.clean (comparison_value x y),
      order_run cfg cx state x y⟩
  · intro e o step code
    cases dispatch (k := .lt) (x := x) (y := y) step code with
    | pure _ _ allowed => exact False.elim ((by decide : Opcode.lt.name ∉ maths) allowed)
    | compare _ test => exact order_inputs state test (order_code x y)

end JsProof.JSCert.Typed.Invariant.Numeric
