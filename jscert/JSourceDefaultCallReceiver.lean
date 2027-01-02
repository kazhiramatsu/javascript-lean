import JSourceDefaultCallReuse

/-!
Pass the same this-value to both machines. The strict Flow declaration
receives it without boxing, and execution restores the caller's world.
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
  {inputs : List (List Flow.Val)} {answers : List Flow.Val} {subject : Flow.Val}

theorem calling (cmds : List Param.Command) (vs : List Flow.Val) (subject : Flow.Val)
    (s : Flow.World) :
    let m := Param.program cmds
    Flow.Runs (Flow.system m) (Flow.call m "run" vs subject) s
      (.ok (Param.result cmds vs)) s := by
  intro m
  let base : Flow.World := {s with receiver := subject}
  have run := Param.exec_all m base (GuardInput.actual vs) cmds
  rw [Param.normal] at run
  have body : Flow.Runs (Flow.system m) (Flow.Act.finishCall (Flow.execList m (Param.instructions cmds)))
      (Param.state base (GuardInput.actual vs)) (.ok (Param.result cmds vs))
      (Param.state base (Param.result cmds vs)) :=
    Flow.Runs.bind_iff.mpr ⟨_,_,run,.done⟩
  refine .request trivial ?_ .done
  change Flow.Runs _ (Flow.Act.enter (Flow.Env.params ["x"] vs) subject
    (Flow.Act.finishCall (Flow.execList m (Param.instructions cmds)))) _ _ _
  refine .read (.write (Flow.Runs.bind_iff.mpr
    ⟨.ok (Param.result cmds vs),Param.state base (Param.result cmds vs),?_,?_⟩))
  · cases vs <;> exact body
  · exact .read (.write .done)

theorem call_iff (cmds : List Param.Command) (vs : List Flow.Val) (subject : Flow.Val)
    (s t : Flow.World) (q : Flow.Reply) :
    let m := Param.program cmds
    Flow.Runs (Flow.system m) (Flow.call m "run" vs subject) s q t ↔
      q = .ok (Param.result cmds vs) ∧ t = s := by
  intro m
  have ran := calling cmds vs subject s
  exact ⟨fun h => h.deterministic ran,fun eq => by rw [eq.1,eq.2]; exact ran⟩

theorem Called.observe (h : Called cfg st fn scope recv cmds source vs after)
    (values : args.val = Formal.argv vs) (caller : Ctx) (t : St) (w : Flow.Val) :
    (∃ out, Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) ∧
      out.val = answer t w) ↔ t = after ∧ w = Param.result cmds vs := by
  constructor
  · rintro ⟨out,run,eq⟩
    exact answer_inj.mp (eq.symm.trans ((h.iff values).mp run))
  · rintro ⟨rfl,rfl⟩
    obtain ⟨out,run⟩ := h.exists_run caller values
    exact ⟨out,run,(h.iff values).mp run⟩

theorem Called.receiver (h : Called cfg st fn scope recv cmds source vs after)
    (values : args.val = Formal.argv vs) (caller : Ctx) :
    ∃ subject, recv.val = .val subject ∧ ∀ (s t : Flow.World) (q : Flow.Reply),
    Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs subject) s q t ↔
      ∃ (w : Flow.Val) (out : E .t_out), Execution.Derives cfg (.expr st caller (F.spec_call_3 fn recv args) out) ∧
        out.val = answer after w ∧ q = .ok w ∧ t = s := by
  obtain ⟨subject,same⟩ : ∃ v, recv.val = .val v :=
    Stored.typed h.input.receiver.typed h.input.receiver.clean
  refine ⟨subject,same,fun s t q => (call_iff cmds vs subject s t q).trans ?_⟩
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨out,run⟩ := h.exists_run caller values
    exact ⟨_,out,run,(h.iff values).mp run,rfl,rfl⟩
  · rintro ⟨w,out,run,result,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((h.observe values caller after w).mp ⟨out,run,result⟩).2,rfl⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.calling
#print axioms JsProof.JSCert.Source.DefaultCall.call_iff
#print axioms JsProof.JSCert.Source.DefaultCall.Called.observe
#print axioms JsProof.JSCert.Source.DefaultCall.Called.receiver
