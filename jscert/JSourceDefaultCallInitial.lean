import JSourceDefaultCallInvoke
import JSourceEnteringInitial

/-! Place the strict function on the initial heap and make a full
[[Call]]. The parameter program is selected by the actual source parser.
The two controls exercise missing arguments and repeated object identity.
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

def Initial (cfg : Input) (src : String) (cmds : List Param.Command)
    (recv : E .t_value) (vs : List Flow.Val) :=
  Param.accept src = some cmds ∧
  Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
  ∃ n st after, ∃ args : E (.seq .t_value),
    Binding.Placed F.state_initial_0 Binding.root cmds (Binding.origin src) n st ∧
    F.sym42 (WithStmt.pointer n) st =
      F.object_alloc_2 F.state_initial_0 (Binding.closure Binding.root cmds (Binding.origin src)) ∧
    args.val = Formal.argv vs ∧
    Called cfg st (WithStmt.pointer n) Binding.root recv cmds (Binding.origin src) vs after ∧
    (∃ out, Execution.Derives cfg (.expr st Binding.caller
      (F.spec_call_3 (WithStmt.pointer n) recv args) out)) ∧
    (∀ out, Execution.Derives cfg (.expr st Binding.caller
      (F.spec_call_3 (WithStmt.pointer n) recv args) out) ↔
        out.val = answer after (Param.result cmds vs)) ∧
    Agrees cfg st Binding.caller (F.spec_call_3 (WithStmt.pointer n) recv args) after cmds vs

theorem initial (cfg : Input) (accepted : Param.accept src = some cmds)
    (receiver : Invariant.Value F.state_initial_0.val recv.val)
    (input : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    Initial cfg src cmds recv vs := by
  obtain ⟨n,st,placed⟩ := Binding.placement src cmds
  obtain ⟨after,invoked⟩ := start (Entering.placed placed receiver input small) cfg
  have eq : input.terms.val = Formal.argv vs := rfl
  exact ⟨accepted,(Param.contract_iff accepted _).mpr rfl,n,st,after,input.terms,placed,
    placed.allocated.mpr ⟨rfl,rfl⟩,eq,invoked,invoked.exists_run Binding.caller eq,
    fun _ => invoked.iff eq,invoked.flow Binding.caller eq⟩

theorem omitted (cfg : Input) :
    Initial cfg Param.example [.reset true] (F.value_prim_1 F.undef_0) [] := by
  apply initial cfg Param.parsed _ (by intro _ h; cases h) (by decide)
  rw [Catch.undefined_value]
  exact .primitive .undef

theorem repeated (cfg : Input) (x : Values.Number) :
    Initial cfg Param.mixed [.write true,.reset false,.write false,.reset true]
      (F.value_prim_1 F.undef_0) [.object 21,.object 21,.primitive (.number x)] := by
  apply initial cfg Param.mixed_ok _ _ (by change 3 ≤ 10^10; decide)
  · rw [Catch.undefined_value]
    exact .primitive .undef
  · have live : Invariant.Value F.state_initial_0.val (.val (.object 21)) :=
      .object (initial_typed_state.builtin (by decide +kernel))
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact live
    · exact live
    · exact .primitive (.number _)

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.initial
#print axioms JsProof.JSCert.Source.DefaultCall.omitted
#print axioms JsProof.JSCert.Source.DefaultCall.repeated
