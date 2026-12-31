import Test262FunctionParameterCutsRead

/-! Traverse the immutable pair-list in source order. Each iteration has fresh function locals, one successful declaration-only direct eval, and the caught syntax error. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionParameterCuts
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.DynamicFunction (Scalar Item Atom Argument Method Builder Form Trace
  Created Host argument converted converted_iff toText Creation construct)
open Objects.DynamicFunction (Ordered Prepared)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)
open FunctionBodyConversion (literal parameter all_arguments parameters)
open Iteration

def check (p : Program) :=
  !p.cases.isEmpty && p.syntaxError && p.cases.all admitted

inductive Inspections : List Pair → Prop where
  | done : Inspections []
  | step : Inspected p f → Inspections ps → Inspections (p::ps)

theorem checked {ps : List Pair} (ok : ps.all admitted = true) : Inspections ps := by
  induction ps with
  | nil => exact .done
  | cons p ps ih =>
    have good := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,seen⟩ := inspected good.1
    exact .step seen (ih good.2)

def Verified (p : Program) :=
  p.cases.isEmpty = false ∧ p.syntaxError = true ∧ Inspections p.cases

theorem verified {p} (ok : check p = true) : Verified p := by
  have ⟨flags,all⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨head,syntaxOk⟩ := Bool.and_eq_true_iff.mp flags
  refine ⟨?_,syntaxOk,checked all⟩
  cases hempty : p.cases.isEmpty
  · rfl
  · rw [hempty] at head
    cases head

end JsProof.Test262.FunctionParameterCuts
