import JSourceImmutableFrame

/-! Use the same formal and actual lists for parameter binding, object setup and the parsed body. -/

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

variable {value : E .t_value} {m u z : T} {free : Bool}
open Script.Global (arguments spelling)


open WithStmt (pointer boxed_value pointer_clean)

variable {fn : E .t_object_loc} {names : E (.seq .t_string)}

variable {vs : List Flow.Val} {outer : List T} {src : String} {cmds : List Param.Command}

theorem Immutable.program (accepted : Param.accept src = some cmds)
    (record : Record st.val l nilV) (context : Typed.Invariant.Context st.val cx.val)
    (strict : cx.val.atN 3 = Concrete.flag true) (first : (cx.val.atN 0).args = l :: outer)
    (input : Formal.Values st.val vs)
    (formal : names.val = ls [GuardInput.key]) (actual : args.val = Formal.argv vs)
    (make : Immutable.Factory cfg (record.installed GuardInput.name false input.input)
      cx fn names args post n)
    (keep : Immutable.Keeps (record.installed GuardInput.name false input.input) post) :
    ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
    ∃ next ready t : E .t_state,
      Formal.Binds cfg st cx vs l GuardInput.key true next ∧
      Response cfg next cx (.node "spec_binding_inst_arg_obj"
        [fn.val,ls [GuardInput.key],Formal.argv vs,l,yes]) (normalOut ready.val emptyRV) ∧
      getKey ((getKey (ready.val.atN 1) l).atN 0) (units arguments) =
        pair Immutable.fixed (Typed.Total.Heap.address n) ∧
      ready.val.atN 0 = post.val.atN 0 ∧
      Param.Slot ready cx (GuardInput.actual vs) ∧ Param.Slot t cx (Param.result cmds vs) ∧
      (∀ out, Control.Runs cfg ready.val cx.val (Sequence.block (Param.body cmds)) out ↔
        out = Param.output t (Param.result cmds vs)) ∧
      (∀ w s, Control.Runs cfg ready.val cx.val (Sequence.block (Param.body cmds)) (Param.output t w) ↔
        Flow.Runs (system (Param.program cmds)) (call (Param.program cmds) "run" vs) s (.ok w) s) := by
  have growth := (record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))).later
  have cell := record.install GuardInput.name false input.input
  obtain ⟨ready,bind,slot,objects,visible⟩ := make.enter keep (context.later growth) strict first cell
  rw [formal,actual] at bind
  obtain ⟨t,stored,_,all,output⟩ := Param.outputs slot cfg cmds
  refine ⟨(Param.contract_iff accepted _).mpr rfl,_,ready,t,
    Formal.fresh cfg cx record GuardInput.name rfl true input,bind,visible,objects,slot,?_,?_,?_⟩
  · rw [Param.result,← Param.normal]
    exact stored
  · rw [Param.result,← Param.normal]
    exact all
  · intro w world
    refine (output _ _).trans (Iff.trans ?_ (Param.call_iff cmds vs world world (.ok w)).symm)
    exact ⟨fun h => ⟨congrArg Except.ok h.2,rfl⟩,fun h => ⟨rfl,Except.ok.inj h.1⟩⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Immutable.program
