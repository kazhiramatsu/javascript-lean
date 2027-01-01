import JPreservationNumericEager

/-!
Build full binary-expression judgments from successive operand
evaluations. Existence uses the actual continuation execution. All
alternative derivations are constrained by the inversion lemmas.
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

theorem combine_source (lhs : Source .t_expr l) (rhs : Source .t_expr w) (k : Opcode) :
    Source .t_expr (combine l k w) :=
  .node rfl (.group11 .expr_binary_op_3) r222 (.args lhs (.args k.source (.args rhs .noArgs)))

theorem combine_code {lhs rhs : E .t_expr}
    (a : lhs.val.ok = true) (b : rhs.val.ok = true) (k : Opcode) :
    (F.expr_binary_op_3 lhs k.term rhs).val = combine lhs.val k rhs.val :=
  node_eq r222 (three_ok a k.source.clean b)

theorem combine_response (lhs : Evaluation cfg start cx l st (num x))
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) v) :
    Response cfg start cx (combine l k w) v := by
  obtain ⟨_,o,_,endValue,_⟩ := computed.existsRun
  have eq := combine_code (lhs := lhs.expr) (rhs := rhs.expr) lhs.source.clean rhs.source.clean k
  refine ⟨⟨F.expr_binary_op_3 lhs.expr k.term rhs.expr,o,eq,endValue,?_⟩,fun step code => operation_force lhs rhs computed step code⟩
  exact .red_expr_binary_op _ _ _ _ _ _ _ (regular k) lhs.run
    (.red_expr_binary_op_1 _ _ _ _ _ _ _ _ rhs.run
      (.red_expr_binary_op_2 _ _ _ _ _ _ _ ((computed.iff (binary_eq k x y)).mpr endValue)))

theorem operation (lhs : Evaluation cfg start cx l st (num x))
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) (normalOut mid.val v))
    (valid : Value mid.val v) (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg start cx (combine l k w) mid v := by
  have eq := combine_code (lhs := lhs.expr) (rhs := rhs.expr) lhs.source.clean rhs.source.clean k
  have typed : Has .t_expr (combine l k w) :=
    eq ▸ (F.expr_binary_op_3 lhs.expr k.term rhs.expr).property
  have src := combine_source lhs.source rhs.source k
  have frame := lhs.frame.trans rhs.frame
  exact ⟨lhs.state,lhs.context,src,typed,rhs.final,frame,valid,
    (combine_response lhs rhs computed).fetch src typed rhs.final (.value valid)
      (Local.pure_read rhs.final (lhs.context.later frame) bridge valid)⟩

theorem comparison_expr (bridge : Projects (Execution.Derives cfg))
    (lhs : Evaluation cfg start cx l st (num x)) (rhs : Evaluation cfg st cx w mid (num y)) :
    Evaluation cfg start cx (combine l .lt w) mid (flag (x.lt y)) :=
  operation lhs rhs (less rhs.final x y) (.primitive (.boolean _)) bridge

theorem arithmetic_expr {b : Objects.Compound.Binary}
    (bridge : Projects (Execution.Derives cfg))
    (lhs : Evaluation cfg start cx l st (num x)) (rhs : Evaluation cfg st cx w mid (num y))
    (tag : MathCode k b) (result : Test262.Compound.ArithmeticNumber.run x y b = some z) :
    Evaluation cfg start cx (combine l k w) mid (num z) :=
  operation lhs rhs (tag.evaluate rhs.final result) (.primitive (.number _)) bridge

end JsProof.JSCert.Typed.Invariant.Numeric
