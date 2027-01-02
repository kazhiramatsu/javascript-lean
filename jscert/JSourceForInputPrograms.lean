import JSourceForInputRecognize

/-! Function-entry boundary and exact agreement on a shared first argument. -/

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


def GuardInput.Agreement (cfg : Input) (src : String) (args : List Flow.Val) (jump : Bool) : Prop :=
  ∃ m st cx, Flow.parse src = .ok m ∧
    m = GuardInput.program jump ∧
    GuardInput.lower m = some (GuardInput.statement jump) ∧
    Typed.Invariant.Source .t_stat (GuardInput.statement jump).val ∧
    GuardInput.Bound cfg st cx (GuardInput.actual args) ∧
    (∀ o, Execution.Derives cfg (.stat st cx (GuardInput.statement jump) o) ↔
      Flow.Runs (system m) (call m "spin" args) (Flow.Module.initial m)
        (.ok .undef) (Flow.Module.initial m) ∧ o = ForLoop.Reference.consumed st) ∧
    (Spin.Infinite cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
        st F.resvalue_empty_0 ↔
      VM.Spins (expand m) (VM.start (call m "spin" args) (Flow.Module.initial m))) ∧
    (∀ budget, Flow.execute m budget "spin" args =
      if Flow.truth (GuardInput.actual args) || budget < 7 then .exhausted
      else .done (.ok .undef) (Flow.Module.initial m)) ∧
    (Flow.truth (GuardInput.actual args) = true →
      ∃ stack : GuardInput.Stack Reply, ∀ k,
        Spin.Prefix cfg cx labels GuardInput.cond F.None_0 (ParsedFor.block jump)
          k st F.resvalue_empty_0 st F.resvalue_empty_0 ∧
        VM.Trace (expand m) (VM.start (call m "spin" args) (Flow.Module.initial m))
          (GuardInput.testing jump args (ParsedFor.frames stack k)))

theorem GuardInput.sound (cfg : Input) {src : String} {jump : Bool} (args : List Flow.Val)
    (accepted : GuardInput.accept src = some jump)
    (state : StateOK st.val) (context : Typed.Invariant.Context st.val cx.val)
    (strict : cx.val.atN 3 = Concrete.flag true)
    (live : Typed.Invariant.Value st.val (.val (GuardInput.actual args))) :
    GuardInput.Agreement cfg src args jump := by
  obtain ⟨_,parsed,lower,rfl⟩ := GuardInput.lowered accepted
  obtain ⟨s,c,bound⟩ := GuardInput.available cfg state context strict live
  exact ⟨_,s,c,parsed,rfl,lower,GuardInput.source_term jump,bound,
    GuardInput.agree_result bound jump,GuardInput.agree_infinite bound jump,
    GuardInput.evaluate jump args,fun on => GuardInput.visits bound on jump⟩

theorem GuardInput.initial (cfg : Input) (jump : Bool) (args : List Flow.Val)
    (live : Typed.Invariant.Value F.state_initial_0.val (.val (GuardInput.actual args))) :
    GuardInput.Agreement cfg (GuardInput.source jump) args jump := by
  apply GuardInput.sound cfg args ((GuardInput.accept_iff _ _).mpr (GuardInput.parsed jump))
    initial_typed_state (initial_typed_context (b:=Branch.bit true) (v:=true) rfl) _ live
  rw [Typed.Invariant.projection (v:=true) rfl]
  rfl

theorem GuardInput.omitted (cfg : Input) (jump : Bool) :
    GuardInput.Agreement cfg (GuardInput.source jump) [] jump :=
  GuardInput.initial cfg jump [] (.primitive .undef)

theorem GuardInput.numeric (cfg : Input) (jump : Bool) (x : Values.Number) (rest : List Flow.Val) :
    GuardInput.Agreement cfg (GuardInput.source jump) (.primitive (.number x) :: rest) jump :=
  GuardInput.initial cfg jump _ (.primitive (.number x))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.sound
#print axioms JsProof.JSCert.Source.GuardInput.initial
#print axioms JsProof.JSCert.Source.GuardInput.omitted
#print axioms JsProof.JSCert.Source.GuardInput.numeric
