import JSourceInvokeSession

/-! Structural syntax needed to use an immediate call as an argument
of another expression. Name is the ES5 string-size condition for the
function's source metadata, independent of the Flow parser. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}

theorem command_source (cmd : Param.Command) : Typed.Invariant.Source .t_stat (Param.tree cmd) := by
  cases cmd with
  | write bit =>
    exact .node rfl (.group29 .stat_expr_1) r918 (.args (Param.store_source bit) .noArgs)
  | reset jump => exact Param.source jump false

theorem body_source (cmds : List Param.Command) :
    Typed.Invariant.Source (.seq .t_stat) (ls (Param.body cmds)) := by
  induction cmds with
  | nil =>
    have src : Typed.Invariant.Source .t_stat Param.ret.val := by
      rw [Param.code]
      exact .node rfl (.group29 .stat_return_1) r936
        (.args (.some (Local.identifier_source GuardInput.name)) .noArgs)
    exact .cons src .nil
  | cons c _ ih => exact .cons (command_source c) ih

theorem program_source (cmds : List Param.Command) :
    Typed.Invariant.Source .t_prog (Binding.code cmds).val := by
  rw [Binding.code_eq]
  have block : Typed.Invariant.Source .t_stat (Sequence.block (Param.body cmds)) :=
    .node rfl (.group28 .stat_block_1) r904 (.args (body_source cmds) .noArgs)
  have item : Typed.Invariant.Source .t_element
      (.node "element_stat" [Sequence.block (Param.body cmds)]) :=
    .node rfl (.group10 .element_stat_1) r177 (.args block .noArgs)
  exact .node rfl (.group15 .prog_intro_2) r445
    (.args (.flag true) (.args (.cons item .nil) .noArgs))

theorem anonymous_source (cmds : List Param.Command) (name : Typed.Invariant.Name source.val) :
    Typed.Invariant.Source .t_expr (Creation.syntaxTree cmds source) := by
  have body : Typed.Invariant.Source .t_funcbody (Binding.functionBody cmds source).val := by
    rw [Binding.functionBody,(Binding.declarations cmds).body name.clean]
    exact .node rfl (.group13 .funcbody_intro_2) r290
      (.args (program_source cmds) (.args (.text name) .noArgs))
  have formal : Typed.Invariant.Source (.seq .t_string) Binding.names :=
    .cons (.text GuardInput.name) .nil
  exact .node rfl (.group11 .expr_function_3) r245
    (.args .none (.args formal (.args body .noArgs)))

theorem Ordered.listSyntax (h : Ordered cfg cx st es post vs) :
    Typed.Invariant.Source (.seq .t_expr) (tree es) := by
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact .cons step.source ih

theorem Ordered.expression (h : Ordered cfg cx st es post vs) (cmds : List Param.Command)
    (name : Typed.Invariant.Name source.val) :
    Typed.Invariant.Source .t_expr (immediate cmds source es).val := by
  rw [Invoke.code cmds name.clean h.code h.clean]
  exact .node rfl (.group11 .expr_call_2) r232
    (.args (anonymous_source cmds name) (.args h.listSyntax .noArgs))

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.command_source
#print axioms JsProof.JSCert.Source.Invoke.body_source
#print axioms JsProof.JSCert.Source.Invoke.program_source
#print axioms JsProof.JSCert.Source.Invoke.anonymous_source
#print axioms JsProof.JSCert.Source.Invoke.Ordered.listSyntax
#print axioms JsProof.JSCert.Source.Invoke.Ordered.expression
