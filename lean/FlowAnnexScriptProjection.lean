import FlowAnnexEvalCall
import Test262AnnexScriptRun

/-!
The statement's action runs before the policy sees its poststate.
Changing completion payloads cannot change the chosen statement,
declaration, allocation, comparison or write. This holds at every cut
and includes unsupported executions in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexScriptComposition
open Objects Flow.Linear AnnexScript
open AnnexEval (State Home V Form Block Command Slot Name Outcome)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff step step_iff series)
variable {home : Home} {cs xs ys : AnnexEval.Code} {prior value : Option V} {policy : Policy}
  {s t u : State} {strict flag : Bool} {p : AnnexScript.Program}


def advance (policy : Policy) (c : Command) (prior v : Option V) (t : State) :=
  AnnexEval.carry prior (payload policy c v t)

def statements (policy : Policy) (home : Home) := series (step home) (advance policy)

theorem statements_iff :
    Trace (statements policy home cs prior) s value t ↔
      Follows policy home cs prior s (value,t) := by
  unfold statements
  induction cs generalizing s prior with
  | nil =>
    constructor
    · intro ok
      obtain ⟨rfl,rfl⟩ := done_iff.mp ok
      exact .nil
    · intro ok;cases ok;exact .refl
  | cons c cs ih =>
    rw [AnnexEvalComposition.cons]
    constructor
    · rintro ⟨v,u,first,rest⟩
      exact .cons (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | cons first rest => exact ⟨_,_,step_iff.mpr first,ih.mpr rest⟩

theorem standard_iff :
    Trace (statements standard home cs prior) s value t ↔
      Trace (AnnexEvalComposition.run home cs prior) s value t :=
  statements_iff.trans (follows_iff.trans AnnexEvalComposition.run_iff.symm)

theorem append :
    Trace (statements policy home (xs ++ ys) prior) s value t ↔
      ∃ v m, Trace (statements policy home xs prior) s v m ∧
        Trace (statements policy home ys v) m value t :=
  AnnexEvalComposition.append

theorem change (done : Trace (statements policy home cs prior) s value t)
    (next : Policy) (initial : Option V) :
    ∃ out, Trace (statements next home cs initial) s out t :=
  AnnexEvalComposition.changePolicy done (advance next) initial

theorem sameState {next : Policy} {initial result : Option V}
    (left : Trace (statements policy home cs prior) s value t)
    (right : Trace (statements next home cs initial) s result u) : t = u := by
  obtain ⟨_,same⟩ := change left next initial
  exact (AnnexEvalComposition.unique same right).2

theorem possible (next : Policy) (initial : Option V) :
    (∃ out, Trace (statements policy home cs prior) s out t) ↔
    ∃ out, Trace (statements next home cs initial) s out t :=
  ⟨fun ⟨_,run⟩ => change run next initial,fun ⟨_,run⟩ => change run policy prior⟩

end JsProof.Test262.AnnexScriptComposition
