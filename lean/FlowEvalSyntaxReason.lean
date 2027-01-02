import FlowEvalSyntaxSetup
import Test262EvalSyntaxObserve

/-!
PerformEval when the entire supported inner grammar describes early
errors. Diagnostic evidence preserves the candidate in addition to the
completion. The eval call itself changes no caller state. Allocation of
the thrown object belongs to the surrounding interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSyntaxComposition
open Flow.Linear
open Values (Text)
open GeneratorMeta (V key num str)
open EvalSyntax (State Shell Counter Event Candidate)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {caller : Bool} {e : Event} {k : Counter} {p : EvalSyntax.Task}
  {prog : EvalSyntax.Program} {tasks xs ys : List EvalSyntax.Task} {es : List Event}


def check (text : Text) : Code State Candidate :=
  fetch (AnnexConflict.rescan text) fun ts =>
    fetch (EvalSyntax.recognize ts) fun q => insist (EvalSyntax.rejected {} q) (.done q)

theorem check_eq (text : Text) (s : State) :
    effect (check text) s = (EvalSyntax.diagnose text).map fun q => (q,s) := by
  rw [check,Flow.Linear.lookup,EvalSyntax.diagnose]
  cases AnnexConflict.rescan text with
  | none => rfl
  | some ts =>
    dsimp only [Option.bind,Bind.bind]
    rw [Flow.Linear.lookup]
    cases EvalSyntax.recognize ts with
    | none => rfl
    | some q =>
      dsimp only [Option.bind,Bind.bind]
      cases EvalSyntax.rejected {} q <;> rfl

theorem reason_iff {text q} : Trace (check text) s q t ↔
    EvalSyntax.diagnose text = some q ∧ t = s := by
  rw [Trace,trace_iff,check_eq]
  cases EvalSyntax.diagnose text with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | some q' =>
    dsimp only [Option.map]
    rw [Option.some.injEq,Prod.mk.injEq,Option.some.injEq]
    exact and_congr Iff.rfl eq_comm

def emit : EvalTransfer.Compiler Empty State := fun _ _ p => nomatch p

theorem modeled : EvalTransfer.Models (EvalSyntax.engine State) emit :=
  fun _ _ p => nomatch p

theorem boundary {text site c} :
    Trace (EvalTransfer.perform (EvalSyntax.engine State) emit true site (.primitive (.text text)))
      s c t ↔ c = .syntaxError ∧ ∃ q, Trace (check text) s q t := by
  rw [EvalTransfer.perform_iff modeled]
  constructor
  · intro h
    obtain ⟨rfl,rfl,q,bad⟩ := EvalSyntax.no_execution h
    exact ⟨rfl,q,reason_iff.mpr ⟨bad,rfl⟩⟩
  · rintro ⟨rfl,q,hit⟩
    obtain ⟨bad,rfl⟩ := reason_iff.mp hit
    exact EvalResult.perform_iff.mp ((EvalSyntax.perform_iff _ _ _).mpr ⟨q,bad⟩)

theorem violation {text q} (hit : Trace (check text) s q t) (site : Shell) :
    EvalSyntax.Evidence site.context text q :=
  EvalSyntax.evidence (reason_iff.mp hit).1 _

end JsProof.Test262.EvalSyntaxComposition
