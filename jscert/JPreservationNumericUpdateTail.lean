import JPreservationNumericStep

/-!
Invert the final ToNumber, update selection and PutValue steps. Successful
PutValue returns an empty slot. The operation's saved value, not that
empty slot, is used as the expression's result.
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


theorem Update.write_result (h : Update inc x y)
    (put : Write cfg st cx a (num y) post)
    (step : Execution.Derives cfg (.expr entry cx e out))
    (code : e.val = .node "expr_prepost_3"
      [updateOp pre inc,result "normal" a,normalOut st.val (num x)]) :
    out.val = normalOut post.val (num (shown pre x y)) := by
  cases at_expr_prepost_3 step code (quiet_normal rfl put.state (.value (.primitive (.number x)))) with
  | red_expr_prepost_3 _ cur _ ref tag f bit r i j o _ ok calcEq resultEq write tail =>
    obtain ⟨opEq,target,seen⟩ := triple (unwrap r272 code).2
    obtain ⟨same,n⟩ := update_number (i := i) put.state seen
    rw [same] at write tail
    obtain ⟨next,display⟩ := h.installed (opTag := tag) (f := f) (isPre := bit) (r := r)
      opEq ok n calcEq resultEq
    have slot := Local.normal_slot (a := ref) put.state put.slot target
    have saved := put.put.force write (by
      change op {} _ [ref.val,(asValue j).val] = _
      rw [slot,next]
      exact node_eq r855 (both_ok (put.slot.clean put.state) (clean y)))
    apply updated put.final tail
    change op {} _ [r.val,o.val] = _
    rw [display,saved]
    exact node_eq r273 (both_ok (clean _) (Outcome.clean (.terminated put.final (.normal .empty))))

theorem Update.convert (h : Update inc x y)
    (put : Write cfg st cx a (num y) post)
    (step : Execution.Derives cfg (.expr entry cx e out))
    (code : e.val = .node "expr_prepost_2" [updateOp pre inc,result "normal" a,answer st.val (num x)]) :
    out.val = normalOut post.val (num (shown pre x y)) := by
  cases at_expr_prepost_2 step code (quiet rfl) with
  | red_expr_prepost_2 _ cur _ ref tag input o _ convert tail =>
    obtain ⟨opEq,target,seen⟩ := triple (unwrap r271 code).2
    obtain ⟨same,n⟩ := read_answer seen
    rw [show cur = st from Subtype.ext same] at convert tail
    have got := (to_number put.state x).force convert (by
      change op {} _ [input.val] = _
      rw [n]
      exact node_eq r891 (single_ok (clean x)))
    apply h.write_result put tail
    change op {} _ [tag.val,(F.res_normal_1 ref).val,o.val] = _
    rw [opEq,target,got]
    exact node_eq r272 (three_ok (update_syntax _ _).clean
      ((Result.normal put.slot).clean put.state)
      (Outcome.clean (.terminated put.state (.normal (.value (.primitive (.number x)))))))

theorem Loaded.read_step (h : Loaded cfg start cx l entry a st x)
    (change : Update inc x y) (put : Write cfg st cx a (num y) post)
    (step : Execution.Derives cfg (.expr start cx e out))
    (code : e.val = .node "expr_prepost_1" [updateOp pre inc,normalOut entry.val a]) :
    out.val = normalOut post.val (num (shown pre x y)) := by
  have normal : Normal entry.val a := .reference h.left.reference
  cases at_expr_prepost_1 step code (quiet_normal rfl h.state normal) with
  | red_expr_prepost_1_valid _ cur _ ref tag got _ run tail =>
    obtain ⟨opEq,target⟩ := pair_args (unwrap r270 code).2
    obtain ⟨same,slot⟩ := Shape.read_slot ref.property normal h.state target
    rw [show cur = entry from Subtype.ext same] at run tail
    have read := h.read.force run (by
      change op {} _ [ref.val] = _
      rw [slot]
      exact node_eq r762 (single_ok (normal.clean h.state)))
    apply change.convert put tail
    change op {} _ [tag.val,op {} "res_normal" [ref.val],got.val] = _
    rw [opEq,slot,read,compute_eq (v := result "normal" a) r472
      (single_ok (normal.clean h.state)) rfl]
    exact node_eq r271 (three_ok (update_syntax _ _).clean ((Result.normal normal).clean h.state)
      (answer_ok put.state (.primitive (.number x))))

end JsProof.JSCert.Typed.Invariant.Numeric
