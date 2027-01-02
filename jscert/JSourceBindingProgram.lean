import JSourceBindingFootprint

/-! Link the strict syntax accepted by Param.accept to the binding and
program judgments. The enclosing function call and its continuation are
separate judgments. -/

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

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}

variable {n : Nat} {post after : St}

structure Session (cfg : Input) (st : St) (cx : Ctx) (fn : E .t_object_loc)
    (l : T) (vs : List Flow.Val) (src : String) (cmds : List Param.Command)
    (n : Nat) (mid post ready after : St) : Prop where
  accepted : Param.accept src = some cmds
  formatted : ArgObject.Formats vs.length
  activation : Activation cfg st cx fn (code cmds) l vs n mid post ready
  complete : Complete cfg ready cx cmds vs after

theorem Session.contract (h : Session cfg st cx fn l vs src cmds n mid post ready after) :
    Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] :=
  (Param.contract_iff h.accepted _).mpr rfl

theorem Session.agrees (h : Session cfg st cx fn l vs src cmds n mid post ready after)
    (values : args.val = Formal.argv vs) (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs) s q t ↔
      ∃ (entry : St) (w : Flow.Val) (out : Out),
        Execution.Derives cfg (.expr st cx (invoke fn (code cmds) args) (F.out_void_1 entry)) ∧
        Execution.Derives cfg (.prog entry cx (code cmds) out) ∧
        out.val = Param.output after w ∧ q = .ok w ∧ t = s := by
  refine (h.complete.flow _ _ _).trans ⟨?_,?_⟩
  · rintro ⟨w,out,ok,world,run,value⟩
    exact ⟨_,w,out,h.activation.phases.run values,run,value,ok,world⟩
  · rintro ⟨entered,w,out,start,run,value,ok,world⟩
    have exactState : entered = ready := Subtype.ext
      (Catch.void_input (h.activation.phases.force start (h.activation.phases.invoke_eq values)))
    subst entered
    exact ⟨w,out,ok,world,run,value⟩

theorem Session.force (h : Session cfg st cx fn l vs src cmds n mid post ready after)
    (values : args.val = Formal.argv vs) (u : St)
    (setup : Execution.Derives cfg (.expr st cx (invoke fn (code cmds) args) (F.out_void_1 u)))
    (run : Execution.Derives cfg (.prog u cx (code cmds) out)) :
    u = ready ∧ out.val = Param.output after (Param.result cmds vs) := by
  have exactState : u = ready := Subtype.ext
    (Catch.void_input (h.activation.phases.force setup (h.activation.phases.invoke_eq values)))
  subst u
  exact ⟨rfl,h.complete.exec.mp run⟩

theorem program (cfg : Input) (accepted : Param.accept src = some cmds)
    (h : Frame st cx l) (valid : fn.val.ok = true)
    (lookup : slot (getObj st.val fn.val) "object_formal_parameters_" = present names)
    (input : Formal.Values st.val vs) (formatted : ArgObject.Formats vs.length) :
    ∃ n post ready after, Session cfg st cx fn l vs src cmds n (h.formals input) post ready after := by
  obtain ⟨n,post,ready,activation⟩ :=
    h.activate cfg valid lookup (declarations cmds) input formatted
  obtain ⟨after,complete⟩ := activation.complete
  exact ⟨n,post,ready,after,accepted,formatted,activation,complete⟩

theorem concrete (cfg : Input) (accepted : Param.accept src = some cmds)
    (h : Frame st cx l) (valid : fn.val.ok = true)
    (links : Slots (getObj st.val fn.val) capture (functionBody cmds source).val)
    (input : Formal.Values st.val vs) (small : vs.length ≤ 10^10) :
    ∃ n post ready after,
      Session cfg st cx fn l vs src cmds n (h.formals input) post ready after ∧
      Slots (getObj ready.val fn.val) capture (functionBody cmds source).val := by
  obtain ⟨n,post,ready,after,session⟩ :=
    program cfg accepted h valid links.formal input (ArgObject.decimal small)
  exact ⟨n,post,ready,after,session,session.activation.preserve session.formatted links⟩

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Session.contract
#print axioms JsProof.JSCert.Source.Binding.Session.agrees
#print axioms JsProof.JSCert.Source.Binding.Session.force
#print axioms JsProof.JSCert.Source.Binding.program
#print axioms JsProof.JSCert.Source.Binding.concrete
