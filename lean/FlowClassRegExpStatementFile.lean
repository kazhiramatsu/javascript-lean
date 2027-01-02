import FlowClassRegExpStatementHeapGap

/-! Canonical execution and the former existential file judgement agree.
    Only exact_iff additionally fixes the full concrete output. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

def Complete (strict : Bool) (p : Program) :=
  ∃ i t, Trace strict p initial.heap (produced i) t

theorem complete_iff {strict p} : Complete strict p ↔ Verified p := by
  constructor
  · rintro ⟨i,t,ran⟩
    exact ⟨i,t,evaluated (exact_iff.mp ran)⟩
  rintro ⟨_,_,ok⟩
  exact recover ok (root := (initial.heap.node globalId).getD {}) rfl entry strict

theorem checked_iff {strict p} : Complete strict p ↔ check p = true := by
  refine ⟨?_,fun ok => complete_iff.mpr (verified ok)⟩
  rintro ⟨_,_,ran⟩
  rw [check,exact_iff.mp ran]
  rfl

/-- The discrepancy at the heap level has a concrete witness. This
    synthetic program represents an empty function followed by /a/. -/
def sample : Program := ⟨.functionDecl "tiny",⟨[97],some []⟩⟩

theorem sample_discrepancy :
    (∀ strict, Complete strict sample) ∧
    ∃ j t, Evaluated initial.heap sample j t ∧
      ∀ strict u, ¬ Trace strict sample initial.heap (produced j) u := by
  have ok : check sample = true := by rfl
  obtain ⟨j,t,alt,_,rejected⟩ := heap_gap (verified ok)
  exact ⟨fun _ => checked_iff.mpr ok,j,t,alt,rejected⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete strict p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpStatement.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpStatement.StatementFlow
