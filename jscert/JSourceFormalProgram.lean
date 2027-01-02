import JSourceFormalEntry

/-! One proof from the parsed source through argument installation, body completion and the inferred file contract. -/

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

open Typed.Total.Heap Local
open Script.Global (Expression quiet quiet_normal)
variable {post : E .t_state} {e : Expression} {out : E .t_out}
  {l d k x y a : T} {strict : Bool} {args : E (.seq .t_value)}
  {env : E .t_env_loc} {key : E .t_string}

open Script.Global (six seven nil_eq bit_out false_bit)
variable {mid : E .t_state} {xs rest : T}

variable {bit : Bool} {name : T}

variable {vs : List Flow.Val} {s t : T}

variable {src : String} {cmds : List Param.Command}

def Formal.Agreement (cfg : Input) (src : String) (cmds : List Param.Command)
    (vs : List Flow.Val) (st : E .t_state) (cx : E .t_execution_ctx) (l : T) : Prop :=
  ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
    ∃ next post, Formal.Binds cfg st cx vs l GuardInput.key true next ∧
      Param.Slot next cx (GuardInput.actual vs) ∧
      Param.Slot post cx (Param.result cmds vs) ∧
      (∀ out, Control.Runs cfg next.val cx.val (Sequence.block (Param.body cmds)) out ↔
        out = Param.output post (Param.result cmds vs)) ∧
      (∀ w s, Control.Runs cfg next.val cx.val (Sequence.block (Param.body cmds)) (Param.output post w) ↔
        Flow.Runs (system (Param.program cmds)) (call (Param.program cmds) "run" vs) s (.ok w) s)

theorem Formal.complete (cfg : Input) (accepted : Param.accept src = some cmds)
    (record : Record st.val l nilV) (context : Typed.Invariant.Context st.val cx.val)
    (strict : cx.val.atN 3 = Concrete.flag true) {outer : List T}
    (first : (cx.val.atN 0).args = l :: outer) (input : Formal.Values st.val vs) :
    Formal.Agreement cfg src cmds vs st cx l := by
  obtain ⟨s,bind,slot⟩ := Formal.entry cfg record context strict first input
  obtain ⟨t,stored,_,all,output⟩ := Param.outputs slot cfg cmds
  refine ⟨(Param.contract_iff accepted _).mpr rfl,s,t,bind,slot,?_,?_,?_⟩
  · rw [Param.result,← Param.normal]
    exact stored
  · rw [Param.result,← Param.normal]
    exact all
  · intro w world
    have eq := Param.call_iff cmds vs world world (.ok w)
    refine (output _ _).trans (Iff.trans ?_ eq.symm)
    exact ⟨fun h => ⟨congrArg Except.ok h.2,rfl⟩,fun h => ⟨rfl,Except.ok.inj h.1⟩⟩

theorem Formal.initial (cfg : Input) (accepted : Param.accept src = some cmds)
    (input : Formal.Values F.state_initial_0.val vs) :
    ∃ st cx l, Formal.Agreement cfg src cmds vs st cx l := by
  have context := initial_typed_context (b:=Branch.bit true) (v:=true) rfl
  obtain ⟨n,frame⟩ := Local.FreshEval.available initial_typed_state context
  have strict : (F.execution_ctx_initial_1 (Branch.bit true)).val.atN 3 = Concrete.flag true := by
    rw [Typed.Invariant.projection (v:=true) rfl]
    rfl
  exact ⟨_,_,_,Formal.complete cfg accepted frame.record frame.layout.context
    (frame.inherits.2.trans strict) frame.lexical (input.later frame.layout.growth)⟩

theorem Formal.no_args (cfg : Input) :
    ∃ st cx l, Formal.Agreement cfg Param.example [.reset true] [] st cx l :=
  Formal.initial cfg Param.parsed (by intro x h; cases h)

theorem Formal.two_numbers (cfg : Input) (a b : Values.Number) :
    ∃ st cx l, Formal.Agreement cfg Param.example [.reset true]
      [.primitive (.number a),.primitive (.number b)] st cx l := by
  apply Formal.initial cfg Param.parsed
  intro v member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> exact .primitive (.number _)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Formal.complete
#print axioms JsProof.JSCert.Source.Formal.initial
#print axioms JsProof.JSCert.Source.Formal.no_args
#print axioms JsProof.JSCert.Source.Formal.two_numbers
