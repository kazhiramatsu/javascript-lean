import JSourceCreationCall

/-! Anonymous strict FunctionExpression, JsPrettyRules.v red_expr_function_unnamed.
The creation scope is the caller's actual lexical chain. An unrelated
named-expression rule cannot produce the same None-tagged input. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

def anonymous (cmds : List Param.Command) (source : E .t_string) : E .t_expr :=
  F.expr_function_3 F.None_0 ArgObject.formal (Binding.functionBody cmds source)

def syntaxTree (cmds : List Param.Command) (source : E .t_string) :=
  T.node "expr_function" [absent,Binding.names,(Binding.functionBody cmds source).val]

theorem anonymous_eq (cmds : List Param.Command) (ok : source.val.ok = true) :
    (anonymous cmds source).val = syntaxTree cmds source := by
  change op {} _ [(@F.None_0 .t_string).val,ArgObject.formal.val,
    (Binding.functionBody cmds source).val] = _
  rw [Catch.none_eq,ArgObject.formal_eq]
  exact node_eq r245 (three_ok Catch.none_ok Binding.names_ok (Binding.function_ok cmds ok))

theorem Build.spelling (b : Build st scope cmds source n) : source.val.ok = true := by
  obtain ⟨_,eq⟩ := b.placed.spelling
  exact eq.symm ▸ text_clean _

theorem Build.evaluate (b : Build st scope cmds source n)
    (capture : F.execution_ctx_lexical_env_1 cx = scope)
    (tree : e.val = syntaxTree cmds source) :
    Execution.Derives cfg (.expr st cx e out) ↔ out = b.answer := by
  constructor
  · intro run
    unfold syntaxTree at tree
    cases Local.at_expr_function run tree (quiet rfl) with
    | red_expr_function_unnamed _ _ names body lex _ same child =>
      obtain ⟨_,params,bd⟩ := triple (unwrap r245 tree).2
      have formal : names = ArgObject.formal := Subtype.ext (params.trans ArgObject.formal_eq.symm)
      have code : body = Binding.functionBody cmds source := Subtype.ext bd
      rw [same,capture,formal,code,Binding.strict cmds b.spelling] at child
      exact b.iff.mp child
    | red_expr_function_named =>
      have bad := (unwrap r70 (triple (unwrap r245 tree).2).1).1
      exact False.elim ((by decide : ("Some" : String) ≠ "None") bad)
  · intro eq
    have parsed : e = (anonymous cmds source : Expression) :=
      Subtype.ext (tree.trans (anonymous_eq cmds b.spelling).symm)
    rw [parsed,eq]
    refine .red_expr_function_unnamed st cx ArgObject.formal
      (Binding.functionBody cmds source) scope _ capture.symm ?_
    rw [Binding.strict cmds b.spelling]
    exact b.run

theorem Build.anonymous_iff (b : Build st scope cmds source n)
    (capture : F.execution_ctx_lexical_env_1 cx = scope) :
    Execution.Derives cfg (.expr st cx (anonymous cmds source) out) ↔ out = b.answer :=
  b.evaluate capture (anonymous_eq cmds b.spelling)

theorem Build.expressionResponse (b : Build st scope cmds source n)
    (capture : F.execution_ctx_lexical_env_1 cx = scope) (cfg : Input) :
    Response cfg st cx (syntaxTree cmds source) (normalOut b.result.val (ArgObject.addr n)) :=
  ⟨⟨(anonymous cmds source : Expression),b.answer,anonymous_eq cmds b.spelling,
    b.answer_eq,(b.anonymous_iff capture).mpr rfl⟩,
    fun run tree => (congrArg Subtype.val ((b.evaluate capture tree).mp run)).trans b.answer_eq⟩

theorem Build.as_expression (b : Build st scope cmds source n)
    {args : E (.seq .t_value)} (capture : F.execution_ctx_lexical_env_1 cx = scope) :
    Compose cfg st cx (anonymous cmds source) recvArg args out ↔
      Compose cfg st cx (create scope cmds source) recvArg args out := by
  constructor
  · rintro ⟨u,p,first,child⟩
    exact ⟨u,p,b.iff.mpr ((b.anonymous_iff capture).mp first),child⟩
  · rintro ⟨u,p,first,child⟩
    exact ⟨u,p,(b.anonymous_iff capture).mpr (b.iff.mp first),child⟩

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.anonymous_eq
#print axioms JsProof.JSCert.Source.Creation.Build.spelling
#print axioms JsProof.JSCert.Source.Creation.Build.evaluate
#print axioms JsProof.JSCert.Source.Creation.Build.anonymous_iff
#print axioms JsProof.JSCert.Source.Creation.Build.expressionResponse
#print axioms JsProof.JSCert.Source.Creation.Build.as_expression
