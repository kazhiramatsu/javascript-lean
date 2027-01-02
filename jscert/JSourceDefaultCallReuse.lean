import JSourceDefaultCallFootprint

/-!
A second call may start in the first call's own final state. Its values
may include objects from that state. Both calls share the function,
while the activation records and the arguments objects stay distinct.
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
  {u t d l : T} {xs : List T}
  {ws : List Flow.Val} {recv' : E .t_value} {next : St} {u' : Flow.Val}

theorem Called.preserved (h : Called cfg st fn scope recv cmds source vs after) :
    Later st.val after.val ∧ getObj after.val fn.val = getObj st.val fn.val := by
  obtain ⟨_,alloc⟩ := h.input.state.allocation
  have frame := h.footprint alloc
  exact ⟨frame.later,frame.read h.input.live⟩

theorem Called.resume (h : Called cfg st fn scope recv cmds source vs after)
    (receiver : Invariant.Value after.val recv'.val)
    (actual : Formal.Values after.val ws) (size : ArgObject.Formats ws.length) :
    Entering.Ready after fn scope recv' cmds source ws := by
  refine ⟨h.final.1,?_,h.input.text,receiver,h.preserved.1.accessor _ h.input.thrower,actual,size⟩
  rw [h.preserved.2]
  exact h.input.slots

theorem Called.again (h : Called cfg st fn scope recv cmds source vs after)
    (receiver : Invariant.Value after.val recv'.val)
    (actual : Formal.Values after.val ws) (size : ArgObject.Formats ws.length) :
    ∃ next, Called cfg after fn scope recv' cmds source ws next :=
  start (h.resume receiver actual size) cfg

theorem Called.repeat (h : Called cfg st fn scope recv cmds source vs after) :
    ∃ next, Called cfg after fn scope recv cmds source vs next :=
  h.again (h.input.receiver.later h.preserved.1) (h.input.actual.later h.preserved.1) h.input.formatted

theorem Called.changed (h : Called cfg st fn scope recv cmds source vs after)
    (values : args.val = Formal.argv vs) (v : Flow.Val) :
    ¬ ∃ out, Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) ∧
      out.val = answer st v := by
  rintro ⟨out,run,unchanged⟩
  obtain ⟨_,allocation⟩ := h.input.state.allocation
  exact (h.footprint allocation).changed
    (congrArg Subtype.val (answer_inj.mp (unchanged.symm.trans ((h.iff values).mp run))).1)

theorem retained (first : Footprint s t n vs v)
    (second : Footprint t u (n+3) ws u') :
    getKey (u.atN 1) (index n) = getKey (t.atN 1) (index n) ∧
    ArgObject.Contents u (n+1) vs ∧
    getObj u (ArgObject.addr (n+2)) = WithStmt.shape ∧
    ArgObject.Contents u (n+4) ws ∧
    ArgObject.addr (n+1) ≠ ArgObject.addr (n+4) := by
  have away : ∀ {i j : Nat}, i ≠ j → ArgObject.addr i ≠ ArgObject.addr j :=
    fun ne eq => ne (address_inj.mp eq)
  refine ⟨second.other _ (fun eq => ?_),?_,?_,second.contents,away (by omega)⟩
  · have := index_inj.mp eq
    omega
  · exact (second.pair.other _ (away (by omega)) (away (by omega))).trans first.contents
  · exact (second.pair.other _ (away (by omega)) (away (by omega))).trans first.pair.empty_map

theorem twice (h : Entering.Ready st fn scope recv cmds source vs)
    (counter : Allocation st.val n) (cfg : Input) (caller : Ctx)
    (actual : Formal.Values st.val ws) (size : ArgObject.Formats ws.length) :
    ∃ after next,
      Called cfg st fn scope recv cmds source vs after ∧ Called cfg after fn scope recv cmds source ws next ∧
      Local.Response cfg st caller (invoke fn.val recv.val (Formal.argv vs)) (answer after (Param.result cmds vs)) ∧
      Local.Response cfg after caller (invoke fn.val recv.val (Formal.argv ws)) (answer next (Param.result cmds ws)) ∧
      getKey (next.val.atN 1) (index n) = getKey (after.val.atN 1) (index n) ∧
      ArgObject.Contents next.val (n+1) vs ∧
      getObj next.val (ArgObject.addr (n+2)) = WithStmt.shape ∧
      ArgObject.Contents next.val (n+4) ws ∧
      ArgObject.addr (n+1) ≠ ArgObject.addr (n+4) := by
  obtain ⟨after,one⟩ := start h cfg
  have receipt := one.footprint counter
  obtain ⟨next,two⟩ := one.again (h.receiver.later receipt.later) (actual.later receipt.later) size
  exact ⟨after,next,one,two,one.response caller,two.response caller,retained receipt (two.footprint receipt.final)⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.Called.preserved
#print axioms JsProof.JSCert.Source.DefaultCall.Called.resume
#print axioms JsProof.JSCert.Source.DefaultCall.Called.again
#print axioms JsProof.JSCert.Source.DefaultCall.Called.repeat
#print axioms JsProof.JSCert.Source.DefaultCall.Called.changed
#print axioms JsProof.JSCert.Source.DefaultCall.retained
#print axioms JsProof.JSCert.Source.DefaultCall.twice
