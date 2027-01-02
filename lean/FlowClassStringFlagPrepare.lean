import FlowClassStringFlagUpdate

/-! Distinguish a prototype override in place before allocation from
    changing a freshly created literal. Own assignment and descriptor
    installation run through different ordinary property operations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFlags.FlagFlow
open Objects
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (World State Expected)
open StringScripts.StringFlow (Code V)
open Strings.Protocol (Input)

def alterPlan (i : ObjectId) : Change → Plan Unit
  | .define k a => definePlan i k a
  | .assignThrow k => .read fun r => heapCell.embed (assignThrow r i k)

theorem altered_iff {r i c t} :
    Flow.Runs machine (alterPlan i c) r () t ↔ Altered r i c t := by
  constructor
  · intro ran
    cases c with
    | define => exact .property (define_plan_iff.mp ran)
    | assignThrow =>
      obtain ⟨_,written,rfl⟩ := heapCell.frame.mp (Flow.Runs.read_iff.mp ran)
      exact .method (assigned_iff.mp written)
  intro ready
  cases ready with
  | property ok => exact define_plan_iff.mpr ok
  | method set =>
    exact Flow.Runs.read_iff.mpr (heapCell.frame.mpr ⟨_,assigned_iff.mpr set,rfl⟩)

theorem allocation {r rx i t} :
    Flow.Runs machine (allocate rx.codes) r i t ↔ Allocated r rx i t := by
  rw [Flow.Linear.runs_iff,allocate_effect,Option.some.injEq]
  refine ⟨fun eq => ?_,And.left⟩
  have ok := allocated r rx
  rw [eq] at ok
  exact ok

def preparePlan (rx : Literal) : Update → Plan ObjectId
  | .none => allocate rx.codes
  | .own c => (allocate rx.codes).bind fun i => (alterPlan i c).bind fun _ => .done i
  | .inherited c => (alterPlan prototype c).bind fun _ => allocate rx.codes

theorem prepared_iff {r rx u i t} :
    Flow.Runs machine (preparePlan rx u) r i t ↔ Prepared r rx u i t := by
  constructor
  · intro ran
    cases u with
    | none => exact .direct (allocation.mp ran)
    | own =>
      obtain ⟨_,_,fresh,next⟩ := Flow.Runs.bind_iff.mp ran
      obtain ⟨_,_,set,done⟩ := Flow.Runs.bind_iff.mp next
      cases done
      exact .own (allocation.mp fresh) (altered_iff.mp set)
    | inherited =>
      obtain ⟨_,_,set,fresh⟩ := Flow.Runs.bind_iff.mp ran
      exact .inherited (altered_iff.mp set) (allocation.mp fresh)
  intro ready
  cases ready with
  | direct ok => exact allocation.mpr ok
  | own fresh ok => exact .bind (allocation.mpr fresh) (.bind (altered_iff.mpr ok) .done)
  | inherited ok fresh => exact .bind (altered_iff.mpr ok) (allocation.mpr fresh)

end JsProof.Test262.StringFlags.FlagFlow
