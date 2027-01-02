import JSourceBindingTree

/-! Empty declaration lists and strictness follow from actual traversal
of the compiled syntax, also for arbitrarily many resets and writes. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

theorem reset_eq (jump : Bool) :
    (Param.loop jump false).val = .node "stat_for" [Loop.plain,absent,
      present (Local.identifier GuardInput.key),present (ForLoop.store GuardInput.key false),
      Loop.bodyOf jump] := by
  have cond : (F.Some_1 GuardInput.expr).val = present (Local.identifier GuardInput.key) :=
    ForLoop.some_value (Local.identifier_source GuardInput.name).clean
  have change : (Param.update false).val = present (ForLoop.store GuardInput.key false) :=
    ForLoop.some_value (Param.store_source false).clean
  unfold Param.loop
  change op {} _ [Loop.plain,(@F.None_0 .t_expr).val,(F.Some_1 GuardInput.expr).val,
    (Param.update false).val,(ParsedFor.block jump).val] = _
  rw [Catch.none_eq,cond,change,ParsedFor.block_eq]
  refine node_eq r920 (Catch.five_ok Loop.plain_source.clean Catch.none_ok
    (present_ok (Local.identifier_source GuardInput.name).clean)
    (present_ok (Param.store_source false).clean) ?_)
  rw [← ParsedFor.block_eq]
  exact Param.body_ok jump

theorem statement_vars (c : Param.Command) : collectVars (Param.tree c) = [] := by
  cases c with
  | write b => simp [collectVars,Param.tree,asStatement,Local.identifier,GuardInput.key,
      ForLoop.store,assign,ForLoop.boolean,Script.Series.expr,flag,units,absent,atom]
  | reset b => cases b <;> simp [collectVars,Param.tree,Local.identifier,GuardInput.key,ForLoop.store,
      assign,ForLoop.boolean,Script.Series.expr,flag,units,absent,atom,present,
      reset_eq,Loop.bodyOf,Loop.againStmt,Sequence.block,ls,Loop.plain,emptyLab]

theorem return_vars : collectVars Param.ret.val = [] := by
  simp [Param.code,collectVars,present,Local.identifier,GuardInput.key,units]

theorem body_vars (cmds : List Param.Command) : (Param.body cmds).flatMap collectVars = [] := by
  induction cmds with
  | nil => exact (show collectVars Param.ret.val ++ [] = [] by rw [return_vars]; rfl)
  | cons c cs ih =>
    change collectVars (Param.tree c) ++ (Param.body cs).flatMap collectVars = []
    rw [statement_vars,ih]
    rfl

theorem code_vars (cmds : List Param.Command) : collectVars (code cmds).val = [] := by
  simp [code_eq,raw,Concrete.program,yes,flag,ls,Sequence.block,collectVars,body_vars]

theorem declarations (cmds : List Param.Command) : EvalDeclarations (code cmds).val [] true := by
  have ok := single_ok (code_ok cmds)
  refine ⟨code_ok cmds,?_,?_,?_⟩
  · rw [compute_eq (v := (code cmds).val.atN 0) r446 ok rfl,code_eq]
    rfl
  · rw [code_eq] at ok ⊢
    exact compute_eq r444 ok rfl
  · rw [compute_eq (v := ls (collectVars (code cmds).val)) r447 ok rfl,code_vars]

theorem statement_labels (c : Param.Command) :
    annotate yes [] (Param.tree c) = Param.tree c := by
  cases c with
  | write b => simp [annotate,Param.tree,asStatement,Local.identifier,GuardInput.key,
      ForLoop.store,assign,ForLoop.boolean,Script.Series.expr,flag,units,absent,atom]
  | reset b => cases b <;> simp [annotate,Param.tree,Local.identifier,GuardInput.key,ForLoop.store,
      assign,ForLoop.boolean,Script.Series.expr,flag,units,absent,atom,present,
      reset_eq,Loop.bodyOf,Loop.againStmt,Sequence.block,ls,Loop.plain,emptyLab]

theorem body_labels (cmds : List Param.Command) :
    (Param.body cmds).map (annotate yes []) = Param.body cmds := by
  induction cmds with
  | nil => simp [Param.body,Param.code,annotate,present,Local.identifier,GuardInput.key,units]
  | cons c cs ih =>
    change annotate yes [] (Param.tree c) :: (Param.body cs).map (annotate yes []) = _
    rw [statement_labels,ih]
    rfl

theorem code_labels (cmds : List Param.Command) :
    annotate yes [] (code cmds).val = (code cmds).val := by
  simp [code_eq,raw,Concrete.program,annotate,ls,Sequence.block,body_labels]

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.reset_eq
#print axioms JsProof.JSCert.Source.Binding.statement_vars
#print axioms JsProof.JSCert.Source.Binding.return_vars
#print axioms JsProof.JSCert.Source.Binding.body_vars
#print axioms JsProof.JSCert.Source.Binding.code_vars
#print axioms JsProof.JSCert.Source.Binding.declarations
#print axioms JsProof.JSCert.Source.Binding.statement_labels
#print axioms JsProof.JSCert.Source.Binding.body_labels
#print axioms JsProof.JSCert.Source.Binding.code_labels
