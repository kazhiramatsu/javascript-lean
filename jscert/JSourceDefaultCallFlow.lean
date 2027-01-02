import JSourceDefaultCallRun

/-!
The comparison observes all Flow completions, including exceptions and
changes of world. The JSCert judgment separately records its final state.
The binding frame and arguments object are retained in this state.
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
  {other : St} {u : Flow.Val}

theorem answer_inj : answer after v = answer other u ↔ after = other ∧ v = u := by
  constructor
  · intro eq
    obtain ⟨same,record⟩ := pair_args (T.node.inj eq).2
    have value : T.val v = T.val u := congrArg (fun t => t.atN 1) record
    exact ⟨Subtype.ext same,T.val.inj value⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem observed (h : Local.Response cfg st caller e.val (answer after v)) (other : St) (w : Flow.Val) :
    (∃ out, Execution.Derives cfg (.expr st caller e out) ∧ out.val = answer other w) ↔
      other = after ∧ w = v := by
  constructor
  · rintro ⟨out,run,eq⟩
    exact answer_inj.mp (eq.symm.trans (h.force run rfl))
  · intro eq
    obtain ⟨term,out,shape,value,run⟩ := h.existsRun
    have same : term = e := Subtype.ext shape
    subst term
    exact ⟨out,run,value.trans (answer_inj.mpr eq).symm⟩

def Agrees (cfg : Input) (st : St) (caller : Ctx) (e : Expression) (after : St)
    (cmds : List Param.Command) (vs : List Flow.Val) :=
  ∀ (s t : Flow.World) (q : Flow.Reply),
    Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs) s q t ↔
      ∃ (w : Flow.Val) (out : E .t_out), Execution.Derives cfg (.expr st caller e out) ∧
        out.val = answer after w ∧ q = .ok w ∧ t = s

theorem agrees (h : Local.Response cfg st caller e.val (answer after (Param.result cmds vs))) :
    Agrees cfg st caller e after cmds vs := by
  intro s t q
  refine (Param.call_iff cmds vs s t q).trans ?_
  change q = .ok (Param.compute cmds (GuardInput.actual vs)) ∧ t = s ↔ _
  rw [Param.normal]
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨out,run,value⟩ := (observed h after (Param.result cmds vs)).mpr ⟨rfl,rfl⟩
    exact ⟨_,out,run,value,rfl,rfl⟩
  · rintro ⟨w,out,run,value,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((observed h after w).mp ⟨out,run,value⟩).2,rfl⟩

theorem flow (entry : Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready)
    (complete : Binding.Complete cfg ready cx cmds vs after)
    (values : args.val = Formal.argv vs) (caller : Ctx) :
    Agrees cfg st caller (F.spec_call_default_3 fn recv args) after cmds vs := by
  apply agrees
  rw [terms entry.input values]
  exact response entry complete caller

theorem linked (h : Entering.Ready st fn scope recv cmds source vs)
    (cfg : Input) (accepted : Param.accept src = some cmds) :
    Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
    ∃ n lex fresh cx mid post ready after,
      Entering.Entry cfg st fn scope recv cmds source vs n lex fresh cx mid post ready ∧
      Binding.Complete cfg ready cx cmds vs after ∧
      ∀ caller, Local.Response cfg st caller (call fn.val recv.val vs) (answer after (Param.result cmds vs)) ∧
        ∀ (args : E (.seq .t_value)), args.val = Formal.argv vs →
          Agrees cfg st caller (F.spec_call_default_3 fn recv args) after cmds vs := by
  obtain ⟨n,lex,fresh,cx,mid,post,ready,entry⟩ := h.start cfg
  obtain ⟨after,complete⟩ := entry.binding.complete
  exact ⟨(Param.contract_iff accepted _).mpr rfl,n,lex,fresh,cx,mid,post,ready,after,entry,complete,
    fun caller => ⟨response entry complete caller,fun _ values => flow entry complete values caller⟩⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.answer_inj
#print axioms JsProof.JSCert.Source.DefaultCall.observed
#print axioms JsProof.JSCert.Source.DefaultCall.agrees
#print axioms JsProof.JSCert.Source.DefaultCall.flow
#print axioms JsProof.JSCert.Source.DefaultCall.linked
