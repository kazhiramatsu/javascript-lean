import JSourceDefaultCallDispatch
import JSourceDefaultCallFlow

/-!
A call certificate contains its fresh activation and execution of the
same body. It determines the entire post-state independently of the
caller, and instantiates the comparison with Flow for every world.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}

def Called (cfg : Input) (st : St) (fn : E .t_object_loc) (scope : Local.Path)
    (recv : E .t_value) (cmds : List Param.Command) (source : E .t_string)
    (vs : List Flow.Val) (after : St) : Prop :=
  ∃ n lex fresh cx mid post ready,
    Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready ∧
    Binding.Complete cfg ready cx cmds vs after

theorem start (h : Entering.Ready st fn scope recv cmds source vs) (cfg : Input) :
    ∃ after, Called cfg st fn scope recv cmds source vs after := by
  obtain ⟨n,lex,fresh,cx,mid,post,ready,entry⟩ := h.start cfg
  obtain ⟨after,complete⟩ := entry.binding.complete
  exact ⟨after,n,lex,fresh,cx,mid,post,ready,entry,complete⟩

theorem Called.input (h : Called cfg st fn scope recv cmds source vs after) :
    Entering.Ready st fn scope recv cmds source vs := by
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := h
  exact entry.input

theorem Called.final (h : Called cfg st fn scope recv cmds source vs after) :
    StateOK after.val ∧ Invariant.Value after.val (.val (Param.result cmds vs)) := by
  obtain ⟨_,_,_,_,_,_,_,_,complete⟩ := h
  exact ⟨complete.sequence.effect.final,(complete.stored.read cfg).result⟩

theorem Called.iff (h : Called cfg st fn scope recv cmds source vs after)
    (values : args.val = Formal.argv vs) :
    Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) ↔
      out.val = answer after (Param.result cmds vs) := by
  obtain ⟨_,_,_,_,_,_,_,entry,complete⟩ := h
  have clean : args.val.ok = true := values.symm ▸ entry.input.actual.list.2
  exact (dispatch entry.input.state entry.input.valid entry.input.slots.call
    entry.input.receiver.clean clean).trans (run_iff entry complete values)

theorem Called.exists_run (h : Called cfg st fn scope recv cmds source vs after)
    (caller : Ctx) (values : args.val = Formal.argv vs) :
    ∃ out, Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) := by
  have valid := h.final
  let rv : E .t_resvalue := ⟨_,(Normal.value valid.2).typed valid.1⟩
  exact ⟨F.out_ter_2 after rv,(h.iff values).mpr (emit_normal valid.1 (.value valid.2))⟩

theorem Called.response (h : Called cfg st fn scope recv cmds source vs after) (caller : Ctx) :
    Local.Response cfg st caller (invoke fn.val recv.val (Formal.argv vs))
      (answer after (Param.result cmds vs)) := by
  let args := h.input.actual.terms
  have values : args.val = Formal.argv vs := rfl
  obtain ⟨out,run⟩ := h.exists_run caller values
  have shape : (F.spec_call_3 fn recv args).val = invoke fn.val recv.val (Formal.argv vs) := by
    change op {} _ [fn.val,recv.val,args.val] = _
    rw [values]
    exact node_eq r543 (by simp [h.input.valid,h.input.receiver.clean,h.input.actual.list.2])
  refine ⟨⟨_,_,shape,(h.iff values).mp run,run⟩,?_⟩
  intro e out child tree
  have same : e = F.spec_call_3 fn recv args := Subtype.ext (tree.trans shape.symm)
  exact (h.iff (caller := caller) values).mp (same ▸ child)

theorem Called.flow (h : Called cfg st fn scope recv cmds source vs after)
    (caller : Ctx) (values : args.val = Formal.argv vs) :
    Agrees cfg st caller (F.spec_call_3 fn recv args) after cmds vs := by
  apply agrees
  have shape : (F.spec_call_3 fn recv args).val = invoke fn.val recv.val (Formal.argv vs) := by
    change op {} _ [fn.val,recv.val,args.val] = _
    rw [values]
    exact node_eq r543 (by simp [h.input.valid,h.input.receiver.clean,h.input.actual.list.2])
  rw [shape]
  exact h.response caller

theorem Called.unique {other : St} (h : Called cfg st fn scope recv cmds source vs after)
    (second : Called cfg st fn scope recv cmds source vs other) : after = other := by
  have values : h.input.actual.terms.val = Formal.argv vs := rfl
  obtain ⟨out,run⟩ := h.exists_run (F.execution_ctx_initial_1 F.true_0) values
  exact (answer_inj.mp (((h.iff values).mp run).symm.trans ((second.iff values).mp run))).1

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.start
#print axioms JsProof.JSCert.Source.DefaultCall.Called.input
#print axioms JsProof.JSCert.Source.DefaultCall.Called.final
#print axioms JsProof.JSCert.Source.DefaultCall.Called.iff
#print axioms JsProof.JSCert.Source.DefaultCall.Called.exists_run
#print axioms JsProof.JSCert.Source.DefaultCall.Called.response
#print axioms JsProof.JSCert.Source.DefaultCall.Called.flow
#print axioms JsProof.JSCert.Source.DefaultCall.Called.unique
