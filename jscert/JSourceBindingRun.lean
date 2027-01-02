import JSourceBindingBody

/-! Execute the same return block in both statement and program position.
The correspondence ranges over all Flow completions and final worlds. -/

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

variable {post after : St} {n : Nat}

structure Complete (cfg : Input) (ready : St) (cx : Ctx) (cmds : List Param.Command)
    (vs : List Flow.Val) (after : St) : Prop where
  stored : Param.Slot after cx (Param.result cmds vs)
  sequence : Sequence.Block cfg ready.val cx.val (Param.body cmds) after.val
    (Concrete.result "return" (.val (Param.result cmds vs)))

theorem Activation.complete (h : Activation cfg st cx fn (code cmds) l vs n mid post ready) :
    ∃ after, Complete cfg ready cx cmds vs after := by
  obtain ⟨t,stored,seq⟩ := Param.block h.frame cfg cmds
  rw [Param.normal] at stored seq
  exact ⟨t,stored,seq⟩

theorem Complete.plan (h : Complete cfg ready cx cmds vs after) :
    Script.Series.Plan cfg ready cx [Sequence.block (Param.body cmds)] after.val
      (Concrete.result "return" (.val (Param.result cmds vs))) :=
  Script.Series.Plan.first h.sequence.effect

theorem Complete.exec (h : Complete cfg ready cx cmds vs after) :
    Execution.Derives cfg (.prog ready cx (code cmds) out) ↔
      out.val = Param.output after (Param.result cmds vs) :=
  h.plan.execution_iff (strict := true) (code_eq cmds)

theorem Complete.program (h : Complete cfg ready cx cmds vs after) :
    ∃ out, Execution.Derives cfg (.prog ready cx (code cmds) out) := by
  let result := h.sequence.effect.result
  let final := h.sequence.effect.final
  let r : E .t_res := ⟨_,result.typed final⟩
  exact ⟨F.out_ter_2 after r,h.exec.mpr (emit final result)⟩

theorem Complete.statement (h : Complete cfg ready cx cmds vs after) (o : T) :
    Control.Runs cfg ready.val cx.val (block cmds).val o ↔
      o = Param.output after (Param.result cmds vs) := by
  rw [block_eq]
  exact h.sequence.effect.execution_iff

theorem Complete.observe (h : Complete cfg ready cx cmds vs after) (t : St) (w : Flow.Val) :
    (∃ out, Execution.Derives cfg (.prog ready cx (code cmds) out) ∧ out.val = Param.output t w) ↔
      t = after ∧ w = Param.result cmds vs := by
  refine ⟨?_,?_⟩
  · rintro ⟨out,run,eq⟩
    exact Param.inject.mp (eq.symm.trans (h.exec.mp run))
  · intro matchResult
    obtain ⟨out,run⟩ := h.program
    exact ⟨out,run,(h.exec.mp run).trans (Param.inject.mpr matchResult).symm⟩

theorem Complete.flow (h : Complete cfg ready cx cmds vs after)
    (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs) s q t ↔
      ∃ w out, q = .ok w ∧ t = s ∧ Execution.Derives cfg (.prog ready cx (code cmds) out) ∧
        out.val = Param.output after w := by
  refine (Param.call_iff cmds vs s t q).trans ?_
  change q = .ok (Param.compute cmds (GuardInput.actual vs)) ∧ t = s ↔ _
  rw [Param.normal]
  constructor
  · rintro ⟨rfl,rfl⟩
    obtain ⟨out,run⟩ := h.program
    exact ⟨_,out,rfl,rfl,run,h.exec.mp run⟩
  · rintro ⟨w,out,rfl,rfl,run,value⟩
    exact ⟨congrArg Except.ok (((h.observe after w).mp ⟨out,run,value⟩).2),rfl⟩

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Activation.complete
#print axioms JsProof.JSCert.Source.Binding.Complete.plan
#print axioms JsProof.JSCert.Source.Binding.Complete.exec
#print axioms JsProof.JSCert.Source.Binding.Complete.program
#print axioms JsProof.JSCert.Source.Binding.Complete.statement
#print axioms JsProof.JSCert.Source.Binding.Complete.observe
#print axioms JsProof.JSCert.Source.Binding.Complete.flow
