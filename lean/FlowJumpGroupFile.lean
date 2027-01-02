import FlowJumpGroupRun

/-!
The parser binds the entire Script to a nonempty series of jobs.
Each job resets the shared count and consumes a label stack.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

open JumpGroup (lex parse check)
def Observed (p : JumpGroup.Program) := p ≠ [] ∧ ∃ t, Trace (run p) {} () t

theorem observed_iff : Observed p ↔ JumpGroup.Observed p :=
  and_congr Iff.rfl reports_iff

theorem check_iff : check p = true ↔ Observed p :=
  JumpGroup.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ JumpGroup.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  JumpGroup.replay (pass_iff.mp ok)

end JsProof.Test262.JumpGroupComposition
