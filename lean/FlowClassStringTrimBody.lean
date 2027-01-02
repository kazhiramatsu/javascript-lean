import FlowClassStringTrimReceiver
import FlowClassTagDisplay
import FlowErrorTextRun

/-! The allocated argument object exposes the arguments brand. Error objects instead enter the name and message conversion path with the same receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringTrimTypes.TypesFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence insist insisting expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode allocate fire fires)
open StringTrim.TrimFlow (borrow borrow_iff loan_iff First first_trim dispatch_iff)
open PrimitiveHome (key)

def body (source : Source) (i : ObjectId) : OutcomeCode V :=
  match source with
  | .args _ => Flow.OrdinaryTag.showTag (tags source i) StringMutation.MutationFlow.tagRead (.object i)
  | .error _ => ErrorTextComposition.invoke StringCalls.ops getter (.object i)

theorem tag_read (source i) :
    Flow.OrdinaryTag.Reads machine (tags source i) StringMutation.MutationFlow.tagRead :=
  fun j k r => Flow.OrdinaryAccess.get_iff fires j k r 3

theorem body_effect (source : Source) (i h) :
    effect (body source i) h =
      (ops source i).conversion.call h (.object source.method) (.object i) [] := by
  cases source with
  | args xs => exact Flow.OrdinaryTag.show_effect (tag_read (.args xs) i) _ _
  | error m => exact ErrorTextComposition.invoke_eq StringCalls.ops getter (.object i) h

theorem called_iff {source : Source} {h i s t} :
    (ops source i).conversion.call h (.object source.method) (.object i) [] =
      some (.normal (.primitive (.text s)),t) ↔ Called source h i s t := by
  cases source with
  | error m =>
    exact ErrorText.invoke_iff (ops := StringCalls.ops) (call := getter)
      (h := h) (x := .object i) (out := (.normal (.primitive (.text s)),t))
  | args xs =>
    apply Tagging.run_iff (ops := tags (.args xs) i) (h := h) (v := .object i)
    intro _ _ _ _ _ _ _ _ _ live
    cases live

theorem callable (source : Source) (i h) :
    (ops source i).conversion.callable h (.object source.method) = true := by
  cases source <;> rfl

end JsProof.Test262.StringTrimTypes.TypesFlow
