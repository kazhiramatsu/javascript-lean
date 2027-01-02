import FlowForOfAbruptBody
import Test262ForOfRead

/-!
The enclosing label or function handles only its own transfer. The
scope check precedes the assertion on the counter, and neither can
select the generator's result. The cursor, including terminal effects,
remains part of the certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfAbruptComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Act Region Exit Scalar Counters Cursor Scope Loop LoopResult Fault followed)
open ForOfComposition (Profile Actions Execution generator generator_model execution_iff run run_eq)
variable {s t : Counters} {e : Exit} {p : Loop} {r : LoopResult}


def wrapper (scope : Scope) (exit : Exit) : Query.Op Bool :=
  let finished := exit.finish
  let check := fun (poison : Fault) (test : Exit → Bool) =>
    (follow (W := Unit) finished (.done (.raised poison))).bind fun result => .done (test result)
  match scope with
  | .direct => match finished with
    | .normal _ => .done true
    | _ => .done false
  | .labelled flag poison => check poison (ForOf.leavesOuter flag)
  | .invoke poison n => check poison (ForOf.returned n)
  | .expectThrow poison => check poison ForOf.custom

theorem wrapper_eq (scope : Scope) (exit : Exit) :
    effect (wrapper scope exit) () = some (scope.satisfied exit,()) := by
  cases scope with
  | direct => unfold wrapper Scope.satisfied;cases exit.finish <;> rfl
  | _ => dsimp only [wrapper];rw [sequence,follow_eq];rfl

def evaluate (p : Loop) := ForOfComposition.run (body p.region) p.code {}

def observe (p : Loop) (r : LoopResult) : Query.Op Unit :=
  (wrapper p.scope r.exit).bind fun ok =>
    insist ok (Query.compare (.done r.state.localState.i) (.done p.expected) ForOf.sameNat)

theorem evaluated (p : Loop) (r : LoopResult) :
    Trace (evaluate p) () r () ↔ p.eval = some r := by
  rw [Trace,Query.trace,evaluate,run_eq (acts _)]
  rfl

theorem observed (p : Loop) (r : LoopResult) :
    Trace (observe p r) () () () ↔ p.valid r = true := by
  rw [Trace,Query.trace,observe,Query.bind,Loop.valid,Bool.and_eq_true]
  have step : Query.eval (wrapper p.scope r.exit) = some (p.scope.satisfied r.exit) := by
    rw [Query.eval,wrapper_eq];rfl
  rw [step]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.require_iff,Query.compare_iff]
  rfl

def profile : Profile Loop LoopResult :=
  ⟨ForOf.abrupt,evaluate,observe,evaluated,observed⟩

theorem checked {strict source} (ok : ForOfComposition.Pass profile strict source) :
    ∃ ts p r n, LexedWith ForOf.lexAll strict source ts ∧ ForOf.readLoop ts = some p ∧
      n ≤ p.code.values.length + 1 ∧
      Execution (generator (body p.region)) [] n .undef ⟨.start p.code,{}⟩ r ∧
      Trace (observe p r) () () () ∧
      Trace ForOfComposition.pull r.state.generator .done r.state.generator ∧
      (∀ pending, r.why = .closed pending → r.exit = pending ∧
        r.state.generator.stage = .completed ∧
        Trace ForOfComposition.pull r.state.generator .done r.state.generator) := by
  obtain ⟨ts,p,lexed,parsed,success⟩ := ok
  obtain ⟨r,ran,obs⟩ := ForOfComposition.observations.mp success
  obtain ⟨n,le,steps⟩ := Loop.execution (p := p) ((evaluated p r).mp ran)
  exact ⟨ts,p,r,n,lexed,parsed,le,(execution_iff (generator_model (acts p.region))).mpr steps,
    obs,trace_iff.mpr ((ForOfComposition.pull_eq _).trans (congrArg some (ForOf.completed steps).2)),
    fun _ h => ForOfComposition.closed (acts p.region) ran h⟩

end JsProof.Test262.ForOfAbruptComposition
