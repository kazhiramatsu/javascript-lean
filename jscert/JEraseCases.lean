import JEraseChain
import JInitialProof

/-! Positive complete trees and negative checks on local raw encodings.
A bad slot rules out reusing that binder, not every alternative proof. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000
set_option Elab.async false

namespace JsProof.JSCert.Erasure
open Concrete Typed


theorem misses {s p : String} (h : ¬ p.toList <+: s.toList) : s.startsWith p = false :=
  String.startsWith_string_eq_false_iff.mpr h

theorem hits {s p : String} (h : p.toList <+: s.toList) : s.startsWith p = true :=
  String.startsWith_string_iff.mpr h

theorem bool_ok (b : Bool) : (flag b).ok = true := (payload_literal (.flag b)).1

theorem descriptor_ok : (T.fields {}).ok = true := by simp [T.ok]

theorem initialState_accept : Accept "state" F.state_initial_0 := by
  change sortOK "state" (op {} "state_initial" []) = true
  rw [routedCompute {} [] Total.r983 rfl]
  change sortOK "state" initial = true
  simp (disch := decide) only [sortOK,misses,Total.initial_ok]
  rfl

theorem initialContext_accept :
    Accept "execution_ctx" (F.execution_ctx_initial_1 F.false_0) := by
  have e : op {} "execution_ctx_initial" [no] = ctx rootLex rootLex (pre "prealloc_global") no := by
    rw [routedCompute {} [no] Total.r186 (by simp [no,bool_ok])]
    rfl
  have f : F.false_0.val = no := by
    change op {} "false" [] = _
    rw [routedCompute {} [] Total.r286 rfl]
    rfl
  change sortOK "execution_ctx" (op {} "execution_ctx_initial" [F.false_0.val]) = true
  rw [f,e]
  have g : globalEnv.ok = true := by simp [globalEnv,T.ok]
  have p : (pre "prealloc_global").ok = true := Total.preOk _ (by decide +kernel)
  simp (disch := decide) only [sortOK,misses,ctx,T.ok,rootLex,ls,g,p,no,bool_ok,List.all_cons,List.all_nil]
  rfl

theorem empty_payload : Payload (op {} "resvalue_empty" []) := emptyPayload

theorem bool_convert (b : Bool) :
    op {} "convert_literal_to_prim" [(boolLiteral b).val] = flag b := by
  rw [routedCompute {} [(boolLiteral b).val] Total.r150 (by simp [boolLiteral,T.ok,bool_ok])]
  rfl

theorem bool_value (b : Bool) : (literalValue (boolLiteral b)).val = flag b := by
  change op {} "value_prim" [op {} "convert_literal_to_prim" [(boolLiteral b).val]] = _
  rw [bool_convert]
  exact (payload_literal (.flag b)).value_prim

theorem boolAccepted (b : Bool) :
    Accept "literal" (boolLiteral b) ∧ Accept "value" (literalValue (boolLiteral b)) ∧
    Payload (op {} "convert_literal_to_prim" [(boolLiteral b).val]) ∧
    Payload (literalValue (boolLiteral b)).val := by
  rw [bool_convert,bool_value]
  refine ⟨?_,?_,payload_literal (.flag b),payload_literal (.flag b)⟩
  · simp (disch := decide) only [Accept,sortOK,misses,boolLiteral,bool_ok,T.ok,List.all_cons,List.all_nil]
    rfl
  · unfold Accept
    rw [bool_value]
    simp (disch := decide) only [sortOK,misses,bool_ok]
    rfl

theorem bad_argument_slot :
    sortOK "object_loc" nilV = false ∧ sortOK "list value" nilV = true := by
  simp (disch := decide) only [sortOK,misses,hits,nilV,atom,T.ok,List.all_nil]
  exact ⟨rfl,rfl⟩

theorem bad_descriptor_slot :
    sortOK "attributes" (.fields {}) = false ∧ sortOK "descriptor" (.fields {}) = true := by
  simp (disch := decide) only [sortOK,misses,descriptor_ok]
  exact ⟨rfl,rfl⟩

theorem bad_append (cfg : Input) :
    (model cfg).op "++" [nilV, pair (text "x") (.fields {})] = .fault "++" ∧
    (model cfg).op "&" [nilV, pair (text "x") (.fields {})] =
      ls [pair (text "x") (.fields {})] := by
  have ok : (text "x").ok = true := by simp [text,units,T.ok]
  let args : List T := [nilV,pair (text "x") (.fields {})]
  have all : args.all T.ok = true := by
    simp only [args,nilV,atom,pair,ok,descriptor_ok,T.ok,List.all_cons,List.all_nil,Bool.and_true]
  refine ⟨(except_parse cfg "++" args (by decide)).trans ?_,
    (except_parse cfg "&" args (by decide)).trans ?_⟩
  · rw [routedCompute {} args Total.r41 all]; rfl
  · rw [routedCompute {} args Total.r38 all]; rfl
/-- A node tag must really be a unary node in the dispatch catalog. -/
def UnaryNode (k : String) :=
  catalog.find? (fun (name,n,_) => name == k && n == 1) = some (k,1,"node")

theorem unary_node {k : String} (tag : UnaryNode k) {x : T} (ok : x.ok = true) :
    op {} k [x] = .node k [x] := by
  simp only [op,List.all_cons,List.all_nil,List.length_cons,List.length_nil,ok,
    Bool.and_true,show catalog.find? (fun (name,n,_) => name == k && n == 1) =
      some (k,1,"node") from tag]
  rfl

theorem unary_node_ok {k : String} (tag : UnaryNode k) {x : T} (ok : x.ok = true) :
    (op {} k [x]).ok = true := by
  rw [unary_node tag ok]
  simp only [T.ok,List.all_cons,List.all_nil,ok,Bool.and_true]

theorem terminate_value {s : State} {v : E .t_value} (hs : Accept "state" s)
    (p : Payload v.val) :
    (finish s v).val = .node "out_ter" [s.val,result "normal" v.val] := by
  change op {} "out_ter" [s.val, op {} "res_normal" [op {} "resvalue_value" [v.val]]] = _
  rw [p.resvalue_value,p.wrap,raw_out _ _ p.1,accept_ok hs,ite_eq_left rfl,p.normal]

theorem accepted_exit {s : State} {v : E .t_value} (hs : Accept "state" s)
    (p : Payload v.val) : Accept "out" (finish s v) := by
  unfold Accept
  rw [terminate_value hs p]
  simp (disch := decide) only [sortOK,misses,T.ok,result,emptyLab,atom,List.all_cons,List.all_nil,
    accept_ok hs,p.asValue,p.1,Bool.and_true]
  rfl

theorem accepted_reply {s : State} {v : E .t_value} (hs : Accept "state" s)
    (p : Payload v.val) : Accept "specret value" (F.ret_2 s v) := by
  have e : op {} "ret" [s.val,v.val] = .node "specret_val" [s.val,v.val] := by
    rw [routedCompute {} [s.val,v.val] Total.r486 (by simp [accept_ok hs,p.1])]
    rfl
  change sortOK "specret value" (op {} "ret" [s.val,v.val]) = true
  rw [e]
  simp (disch := decide) only [sortOK,misses,hits,T.ok,List.all_cons,List.all_nil,
    accept_ok hs,p.1,Bool.and_true]
  rfl

theorem accepted_resvalue (b : Bool) :
    Accept "resvalue" (F.resvalue_value_1 (literalValue (boolLiteral b))) ∧
    Payload (F.resvalue_value_1 (literalValue (boolLiteral b))).val := by
  have e : (F.resvalue_value_1 (literalValue (boolLiteral b))).val = flag b :=
    (boolAccepted b).2.2.2.resvalue_value.trans (bool_value b)
  unfold Accept
  rw [e]
  refine ⟨?_,payload_literal (.flag b)⟩
  simp (disch := decide) only [sortOK,misses,bool_ok]
  rfl

theorem node_spec_get_value : UnaryNode "spec_get_value" := Total.r762

theorem node_spec_expr_get_value_1 : UnaryNode "spec_expr_get_value_1" := Total.r725

theorem node_expr_literal : UnaryNode "expr_literal" := Total.r256

theorem node_spec_expr_get_value : UnaryNode "spec_expr_get_value" := Total.r724

theorem node_stat_expr_1 : UnaryNode "stat_expr_1" := Total.r919

theorem node_stat_expr : UnaryNode "stat_expr" := Total.r918

theorem accepted_expr {l : E .t_literal} (h : Accept "literal" l) :
    Accept "expr" (F.expr_literal_1 l) := by
  change sortOK "expr" (op {} "expr_literal" [l.val]) = true
  rw [unary_node node_expr_literal (accept_ok h)]
  simp (disch := decide) only [sortOK,misses,T.ok,List.all_cons,List.all_nil,accept_ok h]
  rfl


end JsProof.JSCert.Erasure

#print axioms JsProof.JSCert.Erasure.misses
#print axioms JsProof.JSCert.Erasure.hits
#print axioms JsProof.JSCert.Erasure.bool_ok
#print axioms JsProof.JSCert.Erasure.descriptor_ok
#print axioms JsProof.JSCert.Erasure.initialState_accept
#print axioms JsProof.JSCert.Erasure.initialContext_accept
#print axioms JsProof.JSCert.Erasure.empty_payload
#print axioms JsProof.JSCert.Erasure.bool_convert
#print axioms JsProof.JSCert.Erasure.bool_value
#print axioms JsProof.JSCert.Erasure.boolAccepted
#print axioms JsProof.JSCert.Erasure.bad_argument_slot
#print axioms JsProof.JSCert.Erasure.bad_descriptor_slot
#print axioms JsProof.JSCert.Erasure.bad_append
#print axioms JsProof.JSCert.Erasure.unary_node
#print axioms JsProof.JSCert.Erasure.unary_node_ok
#print axioms JsProof.JSCert.Erasure.terminate_value
#print axioms JsProof.JSCert.Erasure.accepted_exit
#print axioms JsProof.JSCert.Erasure.accepted_reply
#print axioms JsProof.JSCert.Erasure.accepted_resvalue
#print axioms JsProof.JSCert.Erasure.node_spec_get_value
#print axioms JsProof.JSCert.Erasure.node_spec_expr_get_value_1
#print axioms JsProof.JSCert.Erasure.node_expr_literal
#print axioms JsProof.JSCert.Erasure.node_spec_expr_get_value
#print axioms JsProof.JSCert.Erasure.node_stat_expr_1
#print axioms JsProof.JSCert.Erasure.node_stat_expr
#print axioms JsProof.JSCert.Erasure.accepted_expr
