import JPreservationNumericUpdateRun

/-!
Every successful update has the captured store and the selected result.
The ordinary unary, delete and typeof alternatives cannot execute at a
pre/post operator. GetValue then observes the selected Number.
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


theorem no_special {name : String} (rt : route name 0 = some (name,0,"node"))
    (notMember : name ∉ prepost) : op {} name [] ≠ updateOp pre inc := by
  intro eq
  exact notMember ((unwrap rt eq).1.symm ▸ update_member pre inc)

theorem Loaded.update_response (h : Loaded cfg start cx l entry a st x)
    (change : Update inc x y) (put : Write cfg st cx a (num y) post)
    (pre : Bool) :
    Response cfg start cx (unary pre inc l) (normalOut post.val (num (shown pre x y))) := by
  refine ⟨h.update_run change put pre,?_⟩
  intro e out step code
  cases at_expr_unary_op step code (quiet rfl) with
  | red_expr_delete =>
    exact False.elim (no_special r1007 (by decide) (pair_args (unwrap r280 code).2).1)
  | red_expr_typeof =>
    exact False.elim (no_special r1010 (by decide) (pair_args (unwrap r280 code).2).1)
  | red_expr_unary_op _ _ tag _ _ _ regular =>
    exact False.elim (not_regular (opTag := tag) pre inc (pair_args (unwrap r280 code).2).1 regular)
  | red_expr_prepost _ _ tag _ lhs _ _ read tail =>
    obtain ⟨kind,input⟩ := pair_args (unwrap r280 code).2
    have ready := h.left.response.force read input
    apply h.read_step change put tail
    change op {} _ [tag.val,lhs.val] = _
    rw [kind,ready]
    exact node_eq r270 (both_ok (update_syntax _ _).clean
      (Outcome.clean (.terminated h.state (.normal (.reference h.left.reference)))))

theorem Loaded.update (h : Loaded cfg start cx l entry a st x)
    (change : Update inc x y) (put : Write cfg st cx a (num y) post)
    (pre : Bool) (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg start cx (unary pre inc l) post (num (shown pre x y)) := by
  have src := unary_source pre inc h.left.source
  have eq := unary_eq (p := ⟨l,h.left.typed⟩) pre inc h.left.source.clean
  have typed := (F.expr_unary_op_2 (updateTag pre inc) ⟨l,h.left.typed⟩).property
  rw [eq] at typed
  have frame := (h.left.frame.trans h.frame).trans put.frame
  have valid : Value post.val (num (shown pre x y)) := .primitive (.number _)
  exact ⟨h.left.state,h.left.context,src,typed,put.final,frame,valid,
    (h.update_response change put pre).fetch src typed put.final (.value valid)
      (Local.pure_read put.final (h.left.context.later frame) bridge valid)⟩

end JsProof.JSCert.Typed.Invariant.Numeric
