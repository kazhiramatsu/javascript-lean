import JPreservationLocalAssignment
import JPreservationSwitch

/-!
Expression statements keep their GetValue result, including its final
state. The reverse implication uses the same primitive judgments as
evaluation, and does not presuppose termination or a well-formed output.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

variable {post : St} {p : E .t_expr} {req : E (.request .t_value)} {r : Branch.Receipt}

open Switch (Exact direct)

theorem effect {cmd : Stmt} (hs : StateOK st.val) (hc : Context st.val cx.val)
    (src : Source .t_stat cmd.val) (run : Exact cfg st cx cmd out)
    (finish : StateOK post.val) (frame : Later st.val post.val)
    (res : Result post.val y) (actual : out.val = done post.val y) :
    Effect cfg st.val cx.val cmd.val post.val y := by
  refine ⟨hs,hc,src,cmd.property,finish,post.property,frame,res,
    Runs.adjust run.run rfl rfl rfl actual,?_⟩
  intro o witness
  obtain ⟨z,eq,step⟩ := Runs.project (s := st) (c := cx) (e := cmd) witness
  exact eq.symm.trans ((congrArg Subtype.val (run.unique step)).trans actual)

def asStatement (x : T) := T.node "stat_expr" [x]

theorem Evaluation.statement_tail (h : Evaluation cfg st cx x post v) :
    Exact cfg st cx (F.stat_expr_1_1 (F.ret_2 post h.data)) (F.out_ter_2 post h.data) := by
  have ok : (F.ret_2 post h.data).val.ok = true := by
    rw [ret_value (w := h.data) h.final h.result]
    exact answer_ok h.final (by rw [Shape.canonical h.data.property]; exact h.result)
  refine direct (node_eq r919 (single_ok ok)) (by decide) (i := .stat_expr_1) rfl
    (by rw [ret_value (w := h.data) h.final h.result]; rfl)
    (.red_stat_expr_1 _ _ _ _) ?_
  intro term output code rule
  cases rule with
  | red_stat_expr_1 _ next _ w =>
    have ret := singleton (unwrap r919 code).2
    rw [ret_value (w := h.data) h.final h.result] at ret
    obtain ⟨store,data⟩ := read_answer ret
    rw [show next = post from Subtype.ext store,show w = h.data from Subtype.ext data]

theorem Evaluation.statement_exact (h : Evaluation cfg st cx x post v) :
    Exact cfg st cx (F.stat_expr_1 h.expr) (F.out_ter_2 post h.data) := by
  refine direct (node_eq r918 (single_ok h.source.clean)) (by decide) (i := .stat_expr) rfl rfl
    (.red_stat_expr _ _ _ _ _ h.run h.statement_tail.run) ?_
  intro term output code rule
  cases rule with
  | red_stat_expr _ _ _ _ value read tail =>
    have got := h.force read (singleton (unwrap r918 code).2)
    have eq : value = F.ret_2 post h.data := Subtype.ext
      (got.trans (ret_value (w := h.data) h.final h.result).symm)
    rw [eq] at tail
    exact h.statement_tail.unique tail

theorem Evaluation.statement (h : Evaluation cfg st cx x post v) :
    Effect cfg st.val cx.val (asStatement x) post.val (Concrete.result "normal" v) := by
  have code : (F.stat_expr_1 h.expr).val = asStatement x := node_eq r918 (single_ok h.source.clean)
  have source : Source .t_stat (asStatement x) :=
    .node rfl (.group29 .stat_expr_1) r918 (.args h.source .noArgs)
  rw [← code] at source ⊢
  exact Local.effect h.state h.context source h.statement_exact h.final h.frame
    (.normal (.value h.result)) (value_out (w := h.data) h.final h.result)

end JsProof.JSCert.Typed.Invariant.Local
