import JModelTemplateSubstitution
import Test262TemplateStepsCollect

/-!
Tagged arguments preserve their values. No conversion to text occurs.
The evaluator and heap are parameters so the ordering result applies
to any normal substitution list, including an empty one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateArguments
open Test262
open GeneratorMeta (V)
open TemplateValues (Segment)
open Objects (Heap)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TemplateSubstitution (Models)
variable {A S : Type}

def arguments (read : TemplateSubstitution.Reader A S) :
    List (A × Segment) → Code (Heap S) (List V)
  | [] => .done []
  | (x,_)::xs => (read x).bind fun
    | .normal v => (arguments read xs).bind fun vs => .done (v::vs)
    | _ => .blocked "expected normal substitution"

variable {read : TemplateSubstitution.Reader A S} {f : TemplateExpressions.Flow.Eval A S}

theorem collected (ok : Models read f) (xs : List (A × Segment)) (h : Heap S) :
    effect (arguments read xs) h = TemplateSteps.collect f xs h := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [arguments,Flow.Linear.sequence,ok,TemplateSteps.collect]
    refine ModuleLogic.transition rfl ?_
    rintro ⟨c,t⟩
    cases c with
    | normal v =>
      dsimp only
      rw [Flow.Linear.sequence,ih]
      rfl
    | _ => rfl

theorem arguments_iff {rules : TemplateExpressions.Flow.Rules A S}
    (model : Models read f) (ok : ∀ x h o, f x h = some o ↔ rules x h o)
    {xs : List (A × Segment)} {h t : Heap S} {vs : List V} :
    Ends (arguments read xs) h vs t ↔ TemplateSteps.Collected rules xs h vs t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,collected model,TemplateSteps.collect_iff ok]

end JsProof.JSCert.Registered.TemplateArguments
