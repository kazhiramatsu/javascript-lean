import JPreservationNumericStore

/-!
ES5 §11.13.2. A read can have its own effects. GetValue consumes the
resulting reference in the first intermediate state, then the right-hand
side runs in the state returned by that read. The intervening stores do
not have to be equal, and the location may already have been overwritten.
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

variable {entry : St}

structure Loaded (cfg : Input) (start : St) (cx : Ctx) (l : T)
    (entry : St) (a : T) (st : St) (x : Number) : Prop where
  left : Target cfg start cx l entry a
  state : StateOK entry.val
  frame : Later entry.val st.val
  read : Query cfg entry cx .t_value (.node "spec_get_value" [a]) (answer st.val (num x))

theorem after_right (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) (normalOut mid.val v))
    (put : Write cfg mid cx a v post)
    (step : Execution.Derives cfg (.expr entry cx e out))
    (code : e.val = .node "expr_assign_2" [result "normal" a,answer st.val (num x),k.raw,w]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_2 step code (quiet rfl) with
  | red_expr_assign_2_compound_get_value _ current _ ref tag x₀ val got _ run tail =>
    obtain ⟨target,seen,opEq,input⟩ := quad (unwrap r217 code).2
    obtain ⟨state,old⟩ := read_answer seen
    rw [show current = st from Subtype.ext state] at run tail
    have ready := rhs.force run input
    apply after_binary computed put tail
    change op {} _ [(F.res_normal_1 ref).val,x₀.val,tag.val,got.val] = _
    rw [target,old,opEq,ready]
    exact node_eq r218 (four_ok ((Result.normal put.slot).clean put.state)
      (clean x) k.source.clean (answer_ok rhs.final
        (by rw [Value_asVal rhs.result]; exact rhs.result)))

theorem Loaded.tail (h : Loaded cfg start cx l entry a st x)
    (rhs : Evaluation cfg st cx w mid (num y))
    (computed : Response cfg mid cx (binary k x y) (normalOut mid.val v))
    (put : Write cfg mid cx a v post)
    (step : Execution.Derives cfg (.expr start cx e out))
    (code : e.val = .node "expr_assign_1" [normalOut entry.val a,present k.raw,w]) :
    out.val = normalOut post.val v := by
  have normal : Normal entry.val a := .reference h.left.reference
  cases Local.at_expr_assign_1 step code (quiet_normal rfl h.state normal) with
  | red_expr_assign_1_simple =>
    have eq := (triple (unwrap r216 code).2).2.1
    have none : op {} "None" [] = absent := node_eq r69 rfl
    have clash : ("None" : String) = "Some" := (T.node.inj (none.symm.trans eq)).1
    exact False.elim ((by decide : ("None" : String) ≠ "Some") clash)
  | red_expr_assign_1_compound _ current _ ref tag _ got _ run tail =>
    obtain ⟨stored,opt,input⟩ := triple (unwrap r216 code).2
    have opEq := singleton (unwrap r70 opt).2
    obtain ⟨same,slot⟩ := Shape.read_slot ref.property normal h.state stored
    rw [show current = entry from Subtype.ext same] at run tail
    have read := h.read.force run (by
      change op {} _ [ref.val] = _
      rw [slot]
      exact node_eq r762 (single_ok (normal.clean h.state)))
    apply after_right rhs computed put tail
    change op {} _ [op {} "res_normal" [ref.val],got.val,tag.val,_] = _
    rw [slot,read,opEq,input,compute_eq (v := result "normal" a) r472
      (single_ok (normal.clean h.state)) rfl]
    exact node_eq r217 (four_ok ((Result.normal normal).clean h.state)
      (answer_ok rhs.state (.primitive (.number x))) k.source.clean rhs.source.clean)

end JsProof.JSCert.Typed.Invariant.Numeric
