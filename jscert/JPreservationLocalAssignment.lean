import JPreservationLocalPutResult

/-!
A simple assignment composes three separately determined operations.
The left reference is captured once, before the right expression runs.
PutValue uses that captured reference in the state left by the right
expression. The right expression may itself be an assignment.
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

variable {start next : St} {a : T}

def assign (lhs rhs : T) := T.node "expr_assign" [lhs,absent,rhs]

structure Target (cfg : Input) (start : St) (cx : Ctx) (x : T) (st : St) (a : T) : Prop where
  state : StateOK start.val
  context : Context start.val cx.val
  source : Source .t_expr x
  typed : Has .t_expr x
  frame : Later start.val st.val
  reference : Reference st.val a
  response : Response cfg start cx x (normalOut st.val a)

theorem Resolution.target (h : Resolution cfg st cx k strict l) :
    Target cfg st cx (identifier k) st (reference l k strict) :=
  ⟨h.place.state,h.context,identifier_source h.place.name,identifier_typed h.place.name,
    .refl _,h.place.valid strict,h.response⟩

theorem assign_source (left : Source .t_expr x) (right : Source .t_expr y) :
    Source .t_expr (assign x y) :=
  .node rfl (.group10 .expr_assign_3) r215 (.args left (.args .none (.args right .noArgs)))

theorem assign_eq {lhs rhs : E .t_expr} (good : lhs.val.ok = true) (valid : rhs.val.ok = true) :
    (F.expr_assign_3 lhs F.None_0 rhs).val = assign lhs.val rhs.val := by
  change op {} _ [lhs.val,op {} "None" [],rhs.val] = _
  rw [node_eq (k := "None") (xs := []) r69 rfl]
  exact node_eq r215 (three_ok good (Source.clean (.none (a := .t_binary_op))) valid)

theorem Target.tail (left : Target cfg start cx x st a)
    (rhs : Evaluation cfg st cx y next v) (put : Write cfg next cx a v post)
    (step : Execution.Derives cfg (.expr start cx e out))
    (code : e.val = .node "expr_assign_1" [normalOut st.val a,absent,y]) :
    out.val = normalOut post.val v := by
  cases at_expr_assign_1 step code (quiet_normal rfl rhs.state (.reference left.reference)) with
  | red_expr_assign_1_compound =>
    exact False.elim (some_ne_none (triple (unwrap r216 code).2).2.1)
  | red_expr_assign_1_simple _ current _ ref _ value _ read tail =>
    obtain ⟨stored,_,input⟩ := triple (unwrap r216 code).2
    obtain ⟨same,slot⟩ := Shape.read_slot ref.property (.reference left.reference) rhs.state stored
    rw [show current = st from Subtype.ext same] at read tail
    have seen := rhs.force read input
    apply put.force tail
    change op {} _ [op {} "res_normal" [ref.val],value.val] = _
    have normal : Normal st.val a := .reference left.reference
    rw [slot,seen,compute_eq (v := result "normal" a) r472
      (single_ok (normal.clean rhs.state)) rfl]
    exact node_eq r220 (both_ok ((Result.normal normal).clean rhs.state)
      (answer_ok rhs.final (by rw [Value_asVal rhs.result]; exact rhs.result)))

theorem Target.response_assign (left : Target cfg start cx x st a)
    (rhs : Evaluation cfg st cx y next v) (put : Write cfg next cx a v post) :
    Response cfg start cx (assign x y) (normalOut post.val v) := by
  have normal : Normal st.val a := .reference left.reference
  constructor
  · let lhs : E .t_expr := ⟨x,left.typed⟩
    let slot : E .t_resvalue := ⟨a,normal.typed rhs.state⟩
    exact ⟨F.expr_assign_3 lhs F.None_0 rhs.expr,F.out_ter_2 post rhs.data,
      assign_eq (lhs := lhs) (rhs := rhs.expr) left.source.clean rhs.source.clean,
      value_out (w := rhs.data) put.final put.stored,
      .red_expr_assign _ _ _ _ _ _ (F.out_ter_2 st slot)
        ((left.response.iff (e := lhs) rfl).mpr (emit_normal rhs.state normal))
        (.red_expr_assign_1_simple _ _ _ _ _ _ _ rhs.run
          (put.run (a := slot) (w := rhs.data) rfl rfl))⟩
  · intro term output run code
    cases at_expr_assign run code (quiet rfl) with
    | red_expr_assign _ _ opt _ expr _ lhs seen done =>
      obtain ⟨target,none,input⟩ := triple (unwrap r215 code).2
      have read := left.response.force seen target
      apply left.tail rhs put done
      change op {} _ [lhs.val,opt.val,expr.val] = _
      rw [read,none,input]
      exact node_eq r216 (three_ok (Outcome.clean (.terminated rhs.state (.normal normal)))
        (Source.clean (.none (a := .t_binary_op))) rhs.source.clean)

theorem Target.assign (left : Target cfg start cx x st a)
    (rhs : Evaluation cfg st cx y next v) (put : Write cfg next cx a v post)
    (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg start cx (Local.assign x y) post v := by
  have source := assign_source left.source rhs.source
  have typed : Has .t_expr (Local.assign x y) := by
    have eq := assign_eq (lhs := ⟨x,left.typed⟩) (rhs := rhs.expr)
      left.source.clean rhs.source.clean
    exact eq ▸ (F.expr_assign_3 ⟨x,left.typed⟩ F.None_0 rhs.expr).property
  have frame := (left.frame.trans rhs.frame).trans put.frame
  exact ⟨left.state,left.context,source,typed,put.final,frame,put.stored,
    (left.response_assign rhs put).fetch source typed put.final (.value put.stored)
      (pure_read put.final (left.context.later frame) bridge put.stored)⟩

theorem Resolution.assign (h : Resolution cfg st cx k strict l)
    (rhs : Evaluation cfg st cx y next v)
    (cell : Cell next.val l d k free old)
    (bridge : Projects (Execution.Derives cfg)) :
    Evaluation cfg st cx (Local.assign (identifier k) y) (cell.after rhs.result) v :=
  h.target.assign rhs (cell.write rhs.result strict) bridge

end JsProof.JSCert.Typed.Invariant.Local
