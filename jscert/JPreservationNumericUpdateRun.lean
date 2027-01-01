import JPreservationNumericUpdateTail

/-!
Construct an execution with the exact stored and returned numbers. No
witness for a derived operation is taken from the target execution.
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


def unary (pre inc : Bool) (l : T) := T.node "expr_unary_op" [updateOp pre inc,l]

theorem unary_source (pre inc : Bool) (src : Source .t_expr l) :
    Source .t_expr (unary pre inc l) :=
  .node rfl (.group12 .expr_unary_op_2) r280 (.args (update_syntax pre inc) (.args src .noArgs))

theorem unary_eq {p : E .t_expr} (pre inc : Bool) (ok : p.val.ok = true) :
    (F.expr_unary_op_2 (updateTag pre inc) p).val = unary pre inc p.val :=
  node_eq r280 (both_ok (update_syntax pre inc).clean ok)

theorem Loaded.update_run (h : Loaded cfg start cx l entry a st x)
    (change : Update inc x y) (put : Write cfg st cx a (num y) post)
    (pre : Bool) :
    ∃ (e : Expression) (o : Out), e.val = unary pre inc l ∧
      o.val = normalOut post.val (num (shown pre x y)) ∧
      Execution.Derives cfg (.expr start cx e o) := by
  have normal : Normal entry.val a := .reference h.left.reference
  let lhs : E .t_expr := ⟨l,h.left.typed⟩
  let slot : E .t_resvalue := ⟨a,normal.typed h.state⟩
  have get := (h.read.iff (p := F.spec_get_value_1 slot)
    (node_eq r762 (single_ok (normal.clean h.state)))).mpr
    (ret_value (w := value x) put.state (.primitive (.number x)))
  have cast := ((to_number (cfg := cfg) (cx := cx) put.state x).iff
    (e := F.spec_to_number_1 (value x)) (node_eq r891 (single_ok (clean x)))).mpr
    (applied_out (n := number x) (z := x) put.state rfl)
  have saved := (put.put.iff (e := F.spec_put_value_2 slot (number y)) (by
    change op {} _ [a,(asValue (number y)).val] = _
    rw [pack_number]
    exact node_eq r855 (both_ok (normal.clean h.state) (clean y)))).mpr
    (show (F.out_void_1 post).val = _ from Catch.void_eq put.final)
  exact ⟨F.expr_unary_op_2 (updateTag pre inc) lhs,F.out_ter_2 post (value (shown pre x y)),
    unary_eq (p := lhs) pre inc h.left.source.clean,
    value_out (w := value (shown pre x y)) put.final (.primitive (.number _)),
    .red_expr_prepost _ _ _ _ (F.out_ter_2 entry slot) _ (valid_update pre inc)
      ((h.left.response.iff (e := lhs) rfl).mpr (emit_normal h.state normal))
      (.red_expr_prepost_1_valid _ _ _ _ _ _ _ get
        (.red_expr_prepost_2 _ _ _ _ _ _ _ _ cast
          (.red_expr_prepost_3 _ _ _ _ _ _ _ _ _ _ _ _ (enabled_update pre inc)
            change.apply.symm (chosen pre x y).symm saved (.red_expr_prepost_4 _ _ _ _))))⟩

end JsProof.JSCert.Typed.Invariant.Numeric
