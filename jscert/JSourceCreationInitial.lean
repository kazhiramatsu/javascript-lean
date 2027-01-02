import JSourceCreationExpression
import JSourceEnteringInitial

/-! Strict closure construction from the initial heap and invocation using
its actual return. Param.accept recognizes the exported Flow declaration.
JSCert receives the translated body and formal list via ES5 §13.2, with
the source text retained as metadata. The anonymous expression is a
second way to request the same closure, not an ES5 parse of module syntax.
Arguments here are values already available on the initial heap. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Creation

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open Objects (Object Descriptor)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post next final : St} {cx : Ctx}
  {scope : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e : Expression} {out : E .t_out} {s t x y k m label : T}
  {o : Object} {d : Descriptor} {w : Values.Text}

variable {src : String}

theorem capture : F.execution_ctx_lexical_env_1 Binding.caller = Binding.root := by
  have ok := single_ok (Binding.caller_ctx.clean initial_typed_state)
  apply Subtype.ext
  exact (compute_eq (v := Binding.caller.val.atN 0) r188 ok rfl).trans
    (by rw [Binding.caller_eq]; rfl)

def Initial (cfg : Input) (src : String) (cmds : List Param.Command)
    (recvArg : E .t_value) (vs : List Flow.Val) :=
  Param.accept src = some cmds ∧
  Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
  ∃ (n : Nat) (b : Build F.state_initial_0 Binding.root cmds (Binding.origin src) n)
    (after : St) (args : E (.seq .t_value)),
    args.val = Formal.argv vs ∧
    DefaultCall.Called cfg b.result (pointer n) Binding.root recvArg cmds (Binding.origin src)
      vs after ∧
    Allocation after.val (n+5) ∧
    (∃ out, Compose cfg F.state_initial_0 Binding.caller (create Binding.root cmds
      (Binding.origin src)) recvArg args out) ∧
    (∀ out, Compose cfg F.state_initial_0 Binding.caller (anonymous cmds (Binding.origin src))
      recvArg args out ↔ out.val = DefaultCall.answer after (Param.result cmds vs)) ∧
    (∀ (caller : Ctx) out, Compose cfg F.state_initial_0 caller (create Binding.root cmds
      (Binding.origin src)) recvArg args out ↔
      out.val = DefaultCall.answer after (Param.result cmds vs)) ∧
    (∀ (caller : Ctx) (s t : Flow.World) (q : Flow.Reply),
      Flow.Runs (Flow.system (Param.program cmds)) (Flow.call (Param.program cmds) "run" vs) s q t ↔
        ∃ (v : Flow.Val) (out : Out),
          Compose cfg F.state_initial_0 caller (create Binding.root cmds (Binding.origin src))
            recvArg args out ∧ out.val = DefaultCall.answer after v ∧ q = .ok v ∧ t = s)

theorem initial (cfg : Input) (accepted : Param.accept src = some cmds)
    (recv : Typed.Invariant.Value F.state_initial_0.val recvArg.val)
    (actual : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    Initial cfg src cmds recvArg vs := by
  obtain ⟨n,_,placed⟩ := Binding.placement src cmds
  obtain ⟨b,_⟩ := build placed Binding.caller_thrower
  obtain ⟨after,called⟩ := b.invoke Binding.caller_thrower recv actual (ArgObject.decimal small) cfg
  have eq : actual.terms.val = Formal.argv vs := rfl
  obtain ⟨out,run⟩ := called.exists_run Binding.caller eq
  exact ⟨accepted,(Param.contract_iff accepted _).mpr rfl,n,b,after,actual.terms,eq,called,
    (b.after_call called).1,⟨out,b.compose.mpr run⟩,
    fun _ => (b.as_expression capture).trans (b.returns called eq),
    fun _ _ => b.returns called eq, fun caller => b.flow called caller eq⟩

theorem omitted (cfg : Input) :
    Initial cfg Param.example [.reset true] (F.value_prim_1 F.undef_0) [] := by
  apply initial cfg Param.parsed _ (by intro _ h; cases h) (by decide)
  rw [Catch.undefined_value]
  exact .primitive .undef

theorem repeated (cfg : Input) (x : Values.Number) :
    Initial cfg Param.mixed [.write true,.reset false,.write false,.reset true]
      (F.value_prim_1 F.prim_null_0) [.object 21,.object 21,.primitive (.number x)] := by
  apply initial cfg Param.mixed_ok _ _ (by change 3 ≤ 10^10; decide)
  · have eq : (F.value_prim_1 F.prim_null_0).val = nullV := by
      change op {} "value_prim" [F.prim_null_0.val] = nullV
      rw [show F.prim_null_0.val = nullV from compute_eq (xs := []) r438 rfl rfl]
      exact compute_eq r1016 (single_ok Primitive.null.clean) rfl
    rw [eq]
    exact .primitive .null
  · have live : Typed.Invariant.Value F.state_initial_0.val (.val (.object 21)) :=
      .object (initial_typed_state.builtin (by decide +kernel))
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact live
    · exact live
    · exact .primitive (.number _)

end JsProof.JSCert.Source.Creation

#print axioms JsProof.JSCert.Source.Creation.capture
#print axioms JsProof.JSCert.Source.Creation.initial
#print axioms JsProof.JSCert.Source.Creation.omitted
#print axioms JsProof.JSCert.Source.Creation.repeated
