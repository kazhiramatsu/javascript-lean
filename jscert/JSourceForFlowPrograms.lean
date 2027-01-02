import JSourceForFlowAlignment

/-! Any source accepted by this fragment yields a parsed call and corresponding infinite loop executions. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels emptyLabel)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}

def ParsedFor.Agreement (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (src : String) (jump : Bool) : Prop :=
  ∃ m, Flow.parse src = .ok m ∧
    ParsedFor.lower m = some (ParsedFor.statement jump) ∧
    Typed.Invariant.Source .t_stat (ParsedFor.statement jump).val ∧
    Spin.Infinite cfg cx labels ParsedFor.guard F.None_0
      (ParsedFor.block jump) st F.resvalue_empty_0 ∧
    (∀ o, ¬Execution.Derives cfg (.stat st cx (ParsedFor.statement jump) o)) ∧
    VM.Spins (expand m) (VM.start (call m "spin" []) (Flow.Module.initial m)) ∧
    (∀ n, Flow.execute m n "spin" [] = .exhausted) ∧
    ∃ s stack, ∀ k, Spin.Prefix cfg cx labels ParsedFor.guard F.None_0
        (ParsedFor.block jump) k st F.resvalue_empty_0 st F.resvalue_empty_0 ∧
      VM.Trace (expand m) (VM.start (call m "spin" []) (Flow.Module.initial m))
        (ParsedFor.head jump s (ParsedFor.frames stack k)) ∧
      ParsedFor.Step cfg st cx jump m s
        (ParsedFor.frames stack k) (ParsedFor.frames stack (k+1))

theorem ParsedFor.sound (cfg : Input) (state : StateOK st.val)
    (context : Typed.Invariant.Context st.val cx.val) {src : String} {jump : Bool}
    (accepted : ParsedFor.accept src = some jump) :
    ParsedFor.Agreement cfg st cx src jump := by
  let m := ParsedFor.program jump
  have recognized := (ParsedFor.recognize_iff m jump).mpr rfl
  have lowered : ParsedFor.lower m = some (ParsedFor.statement jump) := by
    rw [ParsedFor.lower,recognized]
    rfl
  have loops := (ParsedFor.iteration cfg state context jump).fixed
  obtain ⟨s,stack,reach⟩ := ParsedFor.reaches jump
  refine ⟨m,(ParsedFor.accept_iff src jump).mp accepted,lowered,ParsedFor.source_term jump,
    loops,loops.no_statement,ParsedFor.enter jump,ParsedFor.exhausted jump,s,stack,?_⟩
  intro k
  obtain ⟨path,steps⟩ := ParsedFor.correspond cfg state context jump m s stack k
  exact ⟨path,reach.trans steps,ParsedFor.align cfg state context jump m s stack k⟩

theorem ParsedFor.examples (cfg : Input) (explicit jump : Bool) :
    ParsedFor.Agreement cfg F.state_initial_0 (F.execution_ctx_initial_1 (Branch.bit true))
      (ParsedFor.source explicit jump) jump :=
  ParsedFor.sound cfg initial_typed_state (initial_typed_context (v:=true) rfl)
    ((ParsedFor.accept_iff _ jump).mpr (ParsedFor.parsed explicit jump))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ParsedFor.sound
#print axioms JsProof.JSCert.Source.ParsedFor.examples
