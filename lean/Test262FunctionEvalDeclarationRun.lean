import Test262FunctionEvalDeclarationRead

/-! Scope over any unobserved ambient foo bindings. The dynamic body and inner eval text must both be permitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionEvalDeclaration
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open AsyncNamedScope (Environment descend named)
open FunctionAnonymousBinding (scanBody Fresh fresh prepared build Gate)

def check (p : Program) := p.all correct

def Verified (p : Program) :=
  ∀ g, Allowed g p → ∀ ambient h, ∃ t, Ran g ambient h p t

theorem verified {p} (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact fun _ _ _ _ => ⟨_,.done⟩
  | cons x xs ih =>
    intro g permission ambient h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,step⟩ := site a permission.1 ambient h
    obtain ⟨u,rest⟩ := ih b g permission.2 ambient t
    exact ⟨u,.next step rest⟩

theorem admitted (p : Program) : Allowed ⟨fun _ => true,fun _ => true⟩ p := by
  induction p with
  | nil => trivial
  | cons x xs ih => exact ⟨⟨rfl,fun _ _ => rfl⟩,ih⟩

end JsProof.Test262.FunctionEvalDeclaration
