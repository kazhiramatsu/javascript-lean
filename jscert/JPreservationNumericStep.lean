import JPreservationNumericUpdate
import JPreservationNumericOrder

/-!
The pre/post choice affects only the returned value, never the value
written. The operation itself uses the same binary64 addition or
subtraction as the compound model.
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
variable {pre inc : Bool} {entry : St} {opTag : E .t_unary_op}
  {f : E .t_unary} {isPre : E .t_bool} {i j : E .t_number}


def Update (inc : Bool) (x y : Number) :=
  math (if inc then "JsNumber.add" else "sub") x (.ofNat 1) = num y

def shown (pre : Bool) (x y : Number) := if pre then y else x

theorem update_iff : Update inc x y ↔
    Test262.Compound.ArithmeticNumber.run x (.ofNat 1) (if inc then .add else .sub) = some y := by
  cases inc with
  | true => exact ExactArithmetic.math_iff .add
  | false => exact ExactArithmetic.math_iff .sub

theorem Update.apply (h : Update inc x y) :
    F.apply_2 (stepOp inc) (number x) = number y := by
  apply Subtype.ext
  exact (compute_eq (v := math (if inc then "JsNumber.add" else "sub") x (.ofNat 1))
    r82 (both_ok (goodAtom _) (clean x)) (by cases inc <;> rfl)).trans h

theorem chosen (pre : Bool) (x y : Number) :
    asValue (choose (holds (Branch.bit pre)) (number y) (number x)) = value (shown pre x y) := by
  cases pre with
  | false => rw [choose,ite_eq_right disabled]; exact pack_number _
  | true =>
    have yes : holds (Branch.bit true) := rfl
    rw [choose,ite_eq_left yes]; exact pack_number _

theorem update_number (state : StateOK st.val) {next : St}
    (h : (F.out_ter_2 next i).val = normalOut st.val (num x)) :
    next = st ∧ i = number x := by
  have n : Value st.val (num x) := .primitive (.number x)
  obtain ⟨same,input⟩ := Local.received (a := asValue i) state n h
  exact ⟨Subtype.ext same,Subtype.ext (unpack_number (u := i) input)⟩

theorem Update.installed {r : E .t_value}
    (h : Update inc x y) (eq : opTag.val = updateOp pre inc)
    (guarded : holds (F.prepost_op_3 opTag f isPre))
    (old : i = number x) (next : j = F.apply_2 f i)
    (result : r = asValue (choose (holds isPre) j i)) :
    asValue j = value y ∧ r = value (shown pre x y) := by
  obtain ⟨fn,bit⟩ := update_parameters (opTag := opTag) (f := f) (isPre := isPre) eq guarded
  rw [fn,old,h.apply] at next
  rw [bit,next,old,chosen] at result
  exact ⟨next.symm ▸ pack_number _,result⟩

theorem updated {r : Number}
    (state : StateOK post.val)
    (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "expr_prepost_4" [num r,normalOut post.val emptyRV]) :
    out.val = normalOut post.val (num r) := by
  cases at_expr_prepost_4 run code (quiet_normal rfl state .empty) with
  | red_expr_prepost_4 _ dst _ v =>
    obtain ⟨raw,reply⟩ := pair_args (unwrap r273 code).2
    rw [show dst = post from Subtype.ext (Catch.void_input reply),
      show v = value r from Subtype.ext raw]
    exact value_out state (.primitive (.number r))

end JsProof.JSCert.Typed.Invariant.Numeric
