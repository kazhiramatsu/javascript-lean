import JErase
import JEraseCases

/-! Complete proof trees for concrete examples. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000
set_option Elab.async false

namespace JsProof.JSCert.Erasure
open Concrete Typed

theorem empty_certificate (cfg : Input) (s : State) (c : Context) (b : E .t_bool)
    (hs : Accept "state" s) (hc : Accept "execution_ctx" c) (hb : Accept "strictness_flag" b) :
    Tracked (table cfg) false true (.prog s c (F.prog_intro_2 b F.nil_0)
      (F.out_ter_2 s F.resvalue_empty_0)) := by
  apply Tracked.infer (b := false) (xs := [])
  · exact Entry.page00 (.red_prog_nil s c b hs hc hb empty_payload)
  · exact fun h => h
  · intro _
    have nil_ok : (op {} "nil" []).ok = true := by
      change nilV.ok = _
      simp [nilV,atom,T.ok]
    have prog_ok : (op {} "prog_intro" [b.val,op {} "nil" []]).ok = true := by
      have e : op {} "prog_intro" [b.val,op {} "nil" []] =
          .node "prog_intro" [b.val,op {} "nil" []] := by
        change op {} "prog_intro" [b.val,nilV] = .node "prog_intro" [b.val,nilV]
        change nilV.ok = true at nil_ok
        simp only [op,accept_ok hb,nil_ok,List.all_cons,List.all_nil]
        rfl
      rw [e]
      simp only [T.ok,List.all_cons,List.all_nil,accept_ok hb,nil_ok,Bool.and_true]
    have out_ok : (op {} "out_ter" [s.val, op {} "res_normal" [op {} "resvalue_empty" []]]).ok = true := by
      rw [empty_payload.wrap,raw_out _ _ empty_payload.1,accept_ok hs,ite_eq_left rfl,empty_payload.normal]
      simp only [T.ok,List.all_cons,List.all_nil,accept_ok hs,result,atom,
        emptyLab,empty_payload.asValue,empty_payload.1,Bool.and_true]
    exact show (s.val.ok && c.val.ok && (op {} "prog_intro" [b.val,op {} "nil" []]).ok &&
        (op {} "out_ter" [s.val, op {} "res_normal" [op {} "resvalue_empty" []]]).ok) = true from by
      simp only [accept_ok hs,accept_ok hc,prog_ok,out_ok,Bool.and_true]
  · simp

theorem empty_initial (cfg : Input) :
    let s := F.state_initial_0
    let c := F.execution_ctx_initial_1 F.false_0
    let g := Judgment.prog s c (F.prog_intro_2 F.false_0 F.nil_0)
      (F.out_ter_2 s F.resvalue_empty_0)
    Typed.Checked cfg g ∧ Concrete.Checked cfg (erase g) := by
  refine checkedProjection (empty_certificate cfg _ _ _ initialState_accept initialContext_accept ?_)
  change sortOK "strictness_flag" (flag false) = true
  simp (disch := decide) only [sortOK,misses,bool_ok]
  rfl

theorem apply_certificate (cfg : Input) (s : State) (c : Context) (b : Bool)
    (hs : Accept "state" s) (hc : Accept "execution_ctx" c) :
    let v := literalValue (boolLiteral b)
    let tail := F.nil_0 (a := .t_value)
    let g := Judgment.spec s c (F.spec_function_proto_apply_get_args_3_2 v (F.ret_2 s tail))
      (F.ret_2 s (F.sym47 v tail))
    Typed.Derives cfg g ∧ Target cfg true false (erase g) := by
  apply explicitProjection
  apply Tracked.infer (b := true) (xs := [])
  · exact Entry.page38 (.red_spec_function_apply_get_args_3 _ _ _ _ _
      hs hs hc (boolAccepted b).2.1 bad_argument_slot.2)
  · exact fun h => h
  · simp
  · simp

theorem boolTree (cfg : Input) (s : State) (c : Context) (b : Bool)
    (hs : Accept "state" s) (hc : Accept "execution_ctx" c) :
    Tracked (table cfg) false true
      (.stat s c (literalStmt (boolLiteral b)) (finish s (literalValue (boolLiteral b)))) := by
  let l := boolLiteral b
  let e := F.expr_literal_1 l
  let v := literalValue l
  let o := finish s v
  let a := F.ret_2 s v
  let D := Tracked (table cfg) false true
  obtain ⟨hl,hv,hp,p⟩ := boolAccepted b
  obtain ⟨hr,q⟩ := accepted_resvalue b
  have he : Accept "expr" e := accepted_expr hl
  have ho : Accept "out" o := accepted_exit hs p
  have ha : Accept "specret value" a := accepted_reply hs p
  have ready : (s.val.ok && c.val.ok) = true := by
    simp only [accept_ok hs,accept_ok hc,Bool.and_true]
  have read : D (.spec s c (F.spec_get_value_1 v) a) := by
    refine .infer (b := false) (xs := [])
      (Entry.page37 (.red_spec_ref_get_value_value s c v hs hc hv p)) (fun h => h) ?_ (by simp)
    have ok : (F.spec_get_value_1 (F.resvalue_value_1 v)).val.ok = true :=
      unary_node_ok node_spec_get_value (accept_ok hr)
    intro _
    simp only [allowed,erase,ready,ok,accept_ok ha,Bool.and_true]
  have step : D (.spec s c (F.spec_expr_get_value_1_1 o) a) := by
    refine .infer (b := false) (xs := [(.spec s c (F.spec_get_value_1 v) a)])
      (Entry.page37 (.red_spec_expr_get_value_1 s s c (F.resvalue_value_1 v) a hs hs hc hr ha q))
      (fun h => h) ?_ (by simpa using read)
    have ok : (F.spec_expr_get_value_1_1 o).val.ok = true :=
      unary_node_ok node_spec_expr_get_value_1 (accept_ok ho)
    intro _
    simp only [allowed,erase,ready,ok,accept_ok ha,Bool.and_true]
  have eval : D (.expr s c e o) := by
    refine .infer (b := false) (xs := [])
      (Entry.page05 (.red_expr_literal s c l v rfl hs hc hl hv hp p)) (fun h => h) ?_ (by simp)
    have tag : e.val = .node "expr_literal" [l.val] :=
      unary_node node_expr_literal (accept_ok hl)
    intro _
    simp only [allowed,erase,ready,accept_ok he,accept_ok ho,Bool.and_true]
    rw [tag]
    rfl
  have expr : D (.spec s c (F.spec_expr_get_value_1 e) a) := by
    refine .infer (b := false) (xs := [(.expr s c e o),(.spec s c (F.spec_expr_get_value_1_1 o) a)])
      (Entry.page37 (.red_spec_expr_get_value s c e o a hs hc he ho ha))
      (fun h => h) ?_ (by simpa using And.intro eval step)
    have ok : (F.spec_expr_get_value_1 e).val.ok = true :=
      unary_node_ok node_spec_expr_get_value (accept_ok he)
    intro _
    simp only [allowed,erase,ready,ok,accept_ok ha,Bool.and_true]
  have done : D (.stat s c (F.stat_expr_1_1 a) o) := by
    refine .infer (b := false) (xs := [])
      (Entry.page00 (.red_stat_expr_1 s s c v hs hs hc hv p)) (fun h => h) ?_ (by simp)
    have ok : (F.stat_expr_1_1 a).val.ok = true :=
      unary_node_ok node_stat_expr_1 (accept_ok ha)
    intro _
    simp only [allowed,erase,ready,ok,accept_ok ho,Bool.and_true]
  refine .infer (b := false)
    (xs := [(.spec s c (F.spec_expr_get_value_1 e) a),(.stat s c (F.stat_expr_1_1 a) o)])
    (Entry.page00 (.red_stat_expr s c e o a hs hc he ho ha))
    (fun h => h) ?_ (by simpa using And.intro expr done)
  have ok : (literalStmt (boolLiteral b)).val.ok = true :=
    unary_node_ok node_stat_expr (accept_ok he)
  intro _
  change (s.val.ok && c.val.ok && (literalStmt (boolLiteral b)).val.ok && o.val.ok) = true
  simp only [ready,ok,accept_ok ho,Bool.and_true]

/-- For either Boolean and every parser input, the six-step typed
tree and the unmodified checked raw tree return the same Boolean,
with exactly the input state in the terminal result. -/
theorem bool_initial (cfg : Input) (b : Bool) :
    let s := F.state_initial_0
    let c := F.execution_ctx_initial_1 F.false_0
    let l := boolLiteral b
    let g := Judgment.stat s c (literalStmt l) (finish s (literalValue l))
    Typed.Checked cfg g ∧
    Concrete.Checked cfg (.stat s.val c.val (literalStmt l).val
      (.node "out_ter" [s.val,result "normal" (flag b)])) := by
  have both := checkedProjection (boolTree cfg _ _ b initialState_accept initialContext_accept)
  refine ⟨both.1,?_⟩
  have r := both.2
  simp only [erase,terminate_value initialState_accept (boolAccepted b).2.2.2,bool_value] at r
  exact r

end JsProof.JSCert.Erasure

#print axioms JsProof.JSCert.Erasure.empty_certificate
#print axioms JsProof.JSCert.Erasure.empty_initial
#print axioms JsProof.JSCert.Erasure.apply_certificate
#print axioms JsProof.JSCert.Erasure.boolTree
#print axioms JsProof.JSCert.Erasure.bool_initial
