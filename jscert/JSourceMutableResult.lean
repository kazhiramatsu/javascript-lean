import JSourceMutableAccept

/-! Characterize every terminal output on both sides, including the state of the lexical cell. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

variable {post : E .t_state} {b jump : Bool}

variable {cmds : List Param.Command} {args : List Flow.Val} {src : String}

def Param.output (t : E .t_state) (w : Flow.Val) :=
  done t.val (Concrete.result "return" (.val w))

theorem Param.inject {t u : E .t_state} {w z : Flow.Val} :
    Param.output u z = Param.output t w ↔ u = t ∧ z = w := by
  constructor
  · intro h
    have state : u.val = t.val := congrArg (fun o => o.atN 0) h
    have value : T.val z = T.val w := congrArg (fun o => (o.atN 1).atN 1) h
    exact ⟨Subtype.ext state,T.val.inj value⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem Param.outputs (slot : Param.Slot st cx v) (cfg : Input) (cmds : List Param.Command) :
    ∃ t, Param.Slot t cx (Param.compute cmds v) ∧
      Typed.Invariant.Source .t_stat (Sequence.block (Param.body cmds)) ∧
      (∀ out, Control.Runs cfg st.val cx.val (Sequence.block (Param.body cmds)) out ↔
        out = Param.output t (Param.compute cmds v)) ∧
      (∀ u w, Control.Runs cfg st.val cx.val (Sequence.block (Param.body cmds)) (Param.output u w) ↔
        u = t ∧ w = Param.compute cmds v) := by
  obtain ⟨t,next,block⟩ := Param.block slot cfg cmds
  exact ⟨t,next,block.effect.source,fun _ => block.effect.execution_iff,
    fun _ _ => block.effect.execution_iff.trans Param.inject⟩

theorem Param.correspond (cfg : Input) (accepted : Param.accept src = some cmds)
    (slot : Param.Slot st cx (GuardInput.actual args)) :
    ∃ m t, Flow.parse src = .ok m ∧ Param.Slot t cx (Param.compute cmds (GuardInput.actual args)) ∧
      ∀ w s, Control.Runs cfg st.val cx.val (Sequence.block (Param.body cmds)) (Param.output t w) ↔
        Flow.Runs (system m) (call m "run" args) s (.ok w) s := by
  obtain ⟨t,next,_,_,outputs⟩ := Param.outputs slot cfg cmds
  refine ⟨_,t,(Param.accept_iff _ _).mp accepted,next,?_⟩
  intro w s
  have machine := Param.call_iff cmds args s s (.ok w)
  refine (outputs _ _).trans (Iff.trans ?_ machine.symm)
  exact ⟨fun h => ⟨congrArg Except.ok h.2,rfl⟩,fun h => ⟨rfl,Except.ok.inj h.1⟩⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.inject
#print axioms JsProof.JSCert.Source.Param.outputs
#print axioms JsProof.JSCert.Source.Param.correspond
