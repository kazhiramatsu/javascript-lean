import FlowTypedArrayInheritanceVisit
import FlowTypedArrayVisitsTable

/-!
Require a complete constructor trace for each runtime configuration.
The selected factory list is obtained from the helper flags. Its
only member is passthrough, even if other factories are available.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayInheritanceComposition
open Objects TypedArrays TypedArrayFamily TypedArrayInheritance Flow.Linear
open TypedArrayProperties (propertyKey)
open DataViewFlow (Trace)
variable {kind : Element} {s r : Side} {key : TypedArrayBrands.Member} {cb : Callback}
  {d : Descriptor} {alias : Option Subject} {f : Features} {enabled : Bool} {family : Family}
  {pr : TypedArrayInheritance.Program} {strict : Bool}


open TypedArrayVisits (Report table expected)

def helper (family : Family) (cb : Callback) (flags : Features) (enabled : Bool) : Code Unit Report :=
  table (fun _ => callback cb) (family.elements enabled) flags.direct

theorem helper_iff {log : Report} :
    Trace (helper family cb f enabled) () log () ↔
      log = [(.passthrough,family.elements enabled)] ∧ Selected cb := by
  rw [helper,TypedArrayVisits.table_iff (good := fun _ _ => Selected cb)
      (fun _ _ => callback_iff),Features.only_passthrough]
  change log = [(.passthrough,family.elements enabled)] ∧ _ ↔ _
  refine and_congr_right fun _ => ?_
  constructor
  · intro all
    obtain ⟨_,_,ok⟩ := visits_nonempty (all .passthrough (.head _))
    exact ok
  · exact fun ok _ _ => visits_iff.mpr (fun _ _ => ok)

theorem visited {log : Report} (ran : Trace (helper family cb f enabled) () log ()) :
    Visits cb.Holds (family.elements enabled) :=
  visits_iff.mpr fun e _ => (helper_iff.mp ran).2.holds e

def program (f : Features) (enabled : Bool) (k : TypedArrayBrands.Member) :
    TypedArrayInheritance.Program → Code Unit Report
  | .link kind lhs rhs => (prototype kind lhs rhs k).bind fun _ => .done []
  | .helper group cb => helper group cb f enabled

def report (enabled : Bool) : TypedArrayInheritance.Program → Report
  | .link .. => []
  | .helper group _ => [(.passthrough,group.elements enabled)]

theorem script_iff {log : Report} :
    Trace (program f enabled key pr) () log () ↔ log = report enabled pr ∧ Verified pr := by
  cases pr with
  | link kind target goal =>
    rw [program,report,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,⟨⟩,run,endState⟩
      cases endState
      exact ⟨rfl,.link (prototype_uniform.mp (Flow.VM.execution_iff.mpr run))⟩
    · rintro ⟨rfl,verified⟩
      cases verified with
      | link all => exact ⟨(),(),Flow.VM.execution_iff.mp (prototype_uniform.mpr all),.done⟩
  | helper group cb =>
    rw [program,helper_iff,report]
    refine and_congr_right fun _ => ?_
    constructor
    · intro selected
      exact .helper selected Features.only_passthrough fun on =>
        visited (f := f) (helper_iff.mpr ⟨rfl,selected⟩)
    · intro verified
      cases verified with
      | helper selected => exact selected

end JsProof.Test262.TypedArrayInheritanceComposition
