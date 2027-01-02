import FlowClassStringHintString

/-! Recover the exact intermediate conversion and its string hint. The TypeError branch is reached only after an abrupt conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

open StringSplitOrder.OrderFlow (methods models)

def call (f : Frame) (a : Argument) : OutcomeCode V :=
  applyPlan (realm f) (methods f.methods) false (evaluate a)

theorem call_iff {f : Frame} {a c t} : Flow.Runs machine (call f a) f.heap c t ↔
    Applied (realm f) f.heap false (fun h => prepare h a) (c,t) :=
  apply_iff (r := realm f) fires (models f.methods) (evaluate_effect a)

theorem converted {f : Frame} {a c t} (run : Flow.Runs machine (call f a) f.heap c t) :
    ∃ v u intermediate, Flow.Runs machine (evaluate a) f.heap v u ∧
      Conversion.Exotic.Converts (realm f).ops.conversion (realm f).ops.toPrimitive
        u (some .string) v intermediate := by
  obtain ⟨v,u,mid,input,step⟩ := actual_hint (call_iff.mp run)
  exact ⟨v,u,mid,evaluate_iff.mpr (prepared input),step⟩

theorem selected_iff {e c} : select e c = true ↔ correct e c := by
  refine ⟨selected,?_⟩
  cases c with
  | normal v => rintro ⟨_,rfl,yes⟩; exact yes
  | typeError => rintro ⟨rfl,_⟩; rfl
  | throwValue => intro no; cases no

end JsProof.Test262.StringHint.HintFlow
