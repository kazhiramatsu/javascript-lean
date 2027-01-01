import JSiteDataKey

/-!
Extend a current-state [[Get]] derivation through reference resolution
and an ordinary expression statement. A representable name is enough
for the abstract syntax predicate. The concrete example uses just x.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 160000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {name : Text} {cfg : Input} {s : State} {v : Objects.Value}

def member (good : Text.Valid name) := F.expr_member_2 F.expr_this_0 (HeapReplay.key good)
def statement (good : Text.Valid name) := F.stat_expr_1 (member good)
def evaluation (s : State) (good : Text.Valid name) (v : Objects.Value) :=
  Judgment.stat s cx (statement good) (DataGet.result s v true true true)

theorem direct_source (good : Text.Representable name) :
    Invariant.Source .t_stat (statement good.1).val := by
  change Invariant.Source .t_stat (op {} "stat_expr" [
    op {} "expr_member" [op {} "expr_this" [],units name]])
  rw [node_eq (k:="expr_this") (xs:=[]) r277 rfl,
    node_eq (k:="expr_member") (xs:=[T.node "expr_this" [],units name]) r257
      (by simp [units,T.ok]),
    node_eq (k:="stat_expr") (xs:=[.node "expr_member" [T.node "expr_this" [],units name]]) r918
      (by simp [units,T.ok])]
  exact .node rfl (.group29 .stat_expr_1) r918
    (.args (.node rfl (.group12 .expr_member_2) r257
      (.args (.node rfl (.group12 .expr_this_0) r277 .noArgs)
        (.args (.text ⟨_,rfl,good⟩) .noArgs))) .noArgs)

theorem evaluate_this (cfg : Input) (s : State) :
    Execution.Derives cfg (.spec s cx (F.spec_expr_get_value_1 F.expr_this_0)
      (F.ret_2 s receiver)) :=
  .red_spec_expr_get_value s cx F.expr_this_0 _ _
    (.red_expr_this s cx receiver this_value)
    (.red_spec_expr_get_value_1 s s cx receiver _ (.red_spec_ref_get_value_value s cx receiver))

theorem evaluate_key (cfg : Input) (s : State) (good : Text.Valid name) :
    let k := HeapReplay.key good
    let value := F.value_prim_1 (F.prim_string_1 k)
    Execution.Derives cfg (.spec s cx (F.spec_expr_get_value_1 (F.expr_literal_1 (F.literal_string_1 k)))
      (F.ret_2 s value)) := by
  intro k value
  exact .red_spec_expr_get_value s cx _ _ _
    (.red_expr_literal s cx (F.literal_string_1 k) value (congrArg F.value_prim_1 (literal_eq good)))
    (.red_spec_expr_get_value_1 s s cx value _ (.red_spec_ref_get_value_value s cx value))

theorem reference (cfg : Input) (s : State) (good : Text.Valid name) :
    Execution.Derives cfg (.expr s cx (member good)
      (F.out_ter_2 s (ref (HeapReplay.key good)))) := by
  let k := HeapReplay.key good
  let v := F.value_prim_1 (F.prim_string_1 k)
  have done := Execution.Derives.red_expr_access_4 (cfg:=cfg) s s cx receiver k (ref k) rfl
  have cast := Execution.Derives.red_spec_to_string_prim (cfg:=cfg) s cx
    (F.prim_string_1 k) k (stringify good)
  have converted := Execution.Derives.red_expr_access_3 s s cx receiver v _ _ cast done
  have checked := Execution.Derives.red_expr_access_2 s s cx receiver v _ _
    (.red_spec_check_object_coercible_return s cx receiver coercible) converted
  have indexed := Execution.Derives.red_expr_access_1 s s cx receiver _ _ _
    (evaluate_key cfg s good) checked
  exact .red_expr_member k s cx _ _ (.red_expr_access s cx _ _ _ _
    (evaluate_this cfg s) indexed)

theorem evaluate {good : Text.Valid name} (read : Execution.Derives cfg (query s good v)) :
    Execution.Derives cfg (evaluation s good v) := by
  let k := HeapReplay.key good
  let value := DataGet.value v true true true
  have accessed := Execution.Derives.red_spec_ref_get_value_ref_b_has_not_primitive_base (cfg:=cfg)
    global s cx (ref k) (DataGet.result s v true true true) _ (ref_property good)
    (ref_object good) (ref_nonprimitive good)
    (by rw [ref_name]; exact read) (.red_spec_ref_get_value_ref_b_1 s s cx value)
  have deref := Execution.Derives.red_spec_expr_get_value_1 s s cx (ref k) _ accessed
  exact .red_stat_expr s cx (member good) _ _
    (.red_spec_expr_get_value s cx _ _ _ (reference cfg s good) deref)
    (.red_stat_expr_1 s s cx value)

theorem hosted_evaluation (table : NoSymbols.Tables cfg) (good : Text.Representable name)
    (h : Hosted cfg s good.1 v) :
    InputOK (evaluation s good.1 v) ∧ Execution.Derives cfg (evaluation s good.1 v) ∧
    Inspection.Certified cfg (evaluation s good.1 v) ∧
    (OutputOK (evaluation s good.1 v) ↔ Value s.val (.val v)) := by
  have input : InputOK (evaluation s good.1 v) :=
    entered h.state h.context (.stat (direct_source good))
  have run := evaluate h.both.execution
  exact ⟨input,run,(NoSymbols.execution_iff table (NoSymbols.ofInput input)).mp run,h.exact⟩

end JsProof.JSCert.Typed.Invariant.PropertyRead
