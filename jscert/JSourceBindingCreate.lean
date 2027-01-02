import JSourceBindingActivation

/-! No existence assumption on either effectful phase.  The concrete
argument-object constructor uses the next fresh object location. -/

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
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

theorem Frame.activate (h : Frame st cx l) (cfg : Input)
    (valid : fn.val.ok = true)
    (lookup : slot (getObj st.val fn.val) "object_formal_parameters_" = present names)
    (plain : EvalDeclarations code.val [] true)
    (input : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) :
    ∃ n post ready, Activation cfg st cx fn code l vs n (h.formals input) post ready := by
  let mid := h.formals input
  have cell := h.cell input
  have growth := h.growth input
  obtain ⟨n,counter⟩ := h.record.state.allocation
  have start : ArgObject.Begin mid.val n :=
    ⟨cell.state,Local.allocation counter h.record.live _,growth.accessor _ h.thrower⟩
  have live := input.later growth
  have ctx := h.context.later growth
  have inputs := ArgObject.inputs cell.state ctx live
  obtain ⟨post,layout,keep,reply⟩ :=
    inputs.created (cfg := cfg) (cx := cx) valid start live rfl formatted
  have make : Immutable.Factory cfg mid cx fn ArgObject.formal input.terms post n :=
    ⟨valid,inputs.formal,inputs.actual,inputs.environment,layout.live,reply⟩
  have carried := keep.cell cell
  have recd := carried.toRecord
  let ready := Immutable.frozen recd arguments_name make.object
  have change := recd.edited (units arguments) Immutable.fixed (ArgObject.addr n)
  have retained := (Immutable.retained carried arguments_name Immutable.distinct make.object).2
  have write := make.bind recd (Immutable.absent _)
  rw [ArgObject.formal_eq] at write
  have phases : Phases cfg st cx fn.val code.val l vs mid ready :=
    ⟨h.record.state,valid,lookup,plain,h.record.state.env_clean h.record.live,h.head,input,
      Formal.fresh cfg cx h.record GuardInput.name rfl true input,cell.state,h.probe input,
      write,retained.state⟩
  obtain ⟨rest,front⟩ := h.lexical
  exact ⟨n,post,ready,h,phases,counter,rfl,make,keep,layout,rfl,change,
    ⟨(ctx.later keep.later).later change.later,h.strict,_,rest,_,front,retained⟩⟩

theorem Frame.exact (h : Frame st cx l) (cfg : Input)
    (valid : fn.val.ok = true)
    (lookup : slot (getObj st.val fn.val) "object_formal_parameters_" = present names)
    (plain : EvalDeclarations code.val [] true)
    (input : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length)
    (values : args.val = Formal.argv vs) :
    ∃ n post ready, Activation cfg st cx fn code l vs n (h.formals input) post ready ∧
      (∀ out, Execution.Derives cfg (.expr st cx (invoke fn code args) out) ↔
        out = F.out_void_1 ready) ∧
      (∀ out, Execution.Derives cfg (.expr (h.formals input) cx
        (F.spec_create_arguments_object_5 fn ArgObject.formal args
          (F.execution_ctx_variable_env_1 cx) F.true_0) out) ↔
        out = F.out_ter_2 post (WithStmt.pointer n)) := by
  obtain ⟨n,post,ready,bound⟩ := h.activate cfg valid lookup plain input formatted
  exact ⟨n,post,ready,bound,fun _ => bound.exact values,fun _ => bound.creation values⟩

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Frame.activate
#print axioms JsProof.JSCert.Source.Binding.Frame.exact
