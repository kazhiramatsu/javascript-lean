import JSourcePipelineContext

/-!
End-to-end examples comparing different lists of strict run exports.
Replacing a stage by a constant can hide a prior difference. Observing
the internal allocation counter distinguishes even an extra identity.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

open Pipe (keep produce reset)

theorem reversed (cfg : Input) :
    Difference cfg [produce.text,reset.text] [reset.text,produce.text] .undef :=
  counterexample cfg (by kernel_rfl)

theorem input_matters (cfg : Input) :
    Difference cfg [keep.text] [reset.text] (Flow.flag true) :=
  counterexample cfg (by kernel_rfl)

theorem doubled (cfg : Input) : Same cfg [reset.text,reset.text] [reset.text] :=
  (equivalent_iff _ _ _).mp (by kernel_rfl)

theorem fused_constant (cfg : Input) :
    Same cfg [produce.text,reset.text] [Param.constantFalse] :=
  (equivalent_iff _ _ _).mp (by kernel_rfl)

theorem masked (cfg : Input) :
    ¬ Same cfg [keep.text] [reset.text] ∧
      Same cfg [keep.text,produce.text] [reset.text,produce.text] :=
  ⟨(input_matters cfg).refutes,(equivalent_iff _ _ _).mp (by kernel_rfl)⟩

theorem empty_identity (cfg : Input) : Same cfg [] [keep.text] :=
  (equivalent_iff _ _ _).mp (by kernel_rfl)

theorem different_counts (cfg : Input) (caller : Ctx) (active : Pipe.Active st recv x) :
    ∃ a b, Executes cfg caller recv st [] x a x ∧
      Executes cfg caller recv st [keep.text] x b x ∧
      Visible st.val a.val b.val ∧ a.val.atN 2 ≠ b.val.atN 2 ∧ a ≠ b := by
  obtain ⟨a,first⟩ := finish cfg (texts := []) (ps := []) rfl active
  obtain ⟨b,second⟩ := finish cfg ((Pipe.parse_iff _ [keep]).mpr rfl) active
  have l : Executes cfg caller recv st [] x a x := first.ran caller
  have r : Executes cfg caller recv st [keep.text] x b x := second.ran caller
  exact ⟨a,b,l,r,visible first.prior second.prior,distinct_states active l r (by decide)⟩

theorem same_address (cfg : Input) :
    ∃ a b, Executes cfg Binding.caller Pipe.receiver F.state_initial_0 [] (.object 21) a (.object 21) ∧
      Executes cfg Binding.caller Pipe.receiver F.state_initial_0 [keep.text] (.object 21) b (.object 21) ∧
      getObj a.val (loc 21) = getObj b.val (loc 21) ∧ a ≠ b := by
  have live := initial_typed_state.builtin (i := 21) (by decide +kernel)
  have input : Pipe.Active F.state_initial_0 Pipe.receiver (.object 21) :=
    ⟨Pipe.basis,Pipe.receiver_valid,.object live⟩
  obtain ⟨a,b,l,r,view,_,diff⟩ := different_counts cfg Binding.caller input
  exact ⟨a,b,l,r,view.objects _ live,diff⟩

theorem rejected_identical :
    let bad := [produce.text,"export function run(x) { for (; x; x = true) { } return x; }",keep.text]
    compare bad bad = none := by
  dsimp only
  rw [compare,Pipe.rejected]
  rfl

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.reversed
#print axioms JsProof.JSCert.Source.Pipeline.input_matters
#print axioms JsProof.JSCert.Source.Pipeline.doubled
#print axioms JsProof.JSCert.Source.Pipeline.fused_constant
#print axioms JsProof.JSCert.Source.Pipeline.masked
#print axioms JsProof.JSCert.Source.Pipeline.empty_identity
#print axioms JsProof.JSCert.Source.Pipeline.different_counts
#print axioms JsProof.JSCert.Source.Pipeline.same_address
#print axioms JsProof.JSCert.Source.Pipeline.rejected_identical
