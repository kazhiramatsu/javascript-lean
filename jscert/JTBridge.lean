import JTChecks
namespace JsProof.JSCert.Typed
open Concrete
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
def truthValue : E .t_value :=
  F.value_prim_1 (F.prim_bool_1 F.true_0)

theorem trueLiteralValue : (literalValue (boolLiteral true)).val = yes := by
  change op {} "value_prim" [op {} "convert_literal_to_prim" [.node "literal_bool" [yes]]] = yes
  have step : op {} "convert_literal_to_prim" [.node "literal_bool" [yes]] = yes := by
    simp only [op, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
    <;> rfl
  rw [step]
  simp only [op, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
  <;> rfl

theorem trueStatement (cfg : Input) (s : State) (c : Context) :
    ∃ o : Outcome, Derives cfg (.stat s c (literalStmt (boolLiteral true)) o) ∧
       (s.val.ok = true → o.val = T.node "out_ter" [s.val, result "normal" yes]) := by
  refine ⟨_, literalStatement cfg s c (boolLiteral true), ?_⟩
  intro hs
  change op {} "out_ter" [s.val,op {} "res_normal" [op {} "resvalue_value" [(literalValue (boolLiteral true)).val]]] = _
  rw [trueLiteralValue]
  have a : op {} "resvalue_value" [yes] = yes := by
    simp only [op, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
    <;> rfl
  have b : op {} "res_normal" [yes] = result "normal" yes := by
    simp only [op, T.ok, yes, flag, List.all_cons, List.all_nil, Bool.and_true]
    <;> rfl
  have h : (result "normal" yes).ok = true := by
    simp [result,yes,flag,atom,emptyLab,asVal,T.ok]
  rw [a,b]
  simp only [op,hs,h,List.all_cons,List.all_nil,Bool.and_true]
  <;> rfl
#print axioms trueLiteralValue
#print axioms trueStatement
end JsProof.JSCert.Typed
