import FlowModuleImportJobs
import FlowDynamicOptionPair
import FlowDynamicOptionAdopt
import Test262DynamicOptionDelivery

/-!
Retain every result, including assertion failure. Delivery may use a
direct handler, return a promise through an async function, or collect
two import promises. All permitted host schedules agree on the notice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 8192
namespace JsProof.Test262.DynamicOptionComposition.Load
open DynamicOption.Load
open Flow.Linear (Code effect fetch insist machine expansion)
open ModuleDynamic (returned)
open ModuleImportSpace (namespaceValue result)

inductive Delivered (b early together : Bool) : Route → Observation → Prop where
  | direct {r} : ModuleImportComposition.Reported .consume b false r → ModuleJSON.Reported b r →
      Delivered b early together .direct (observation r.state [r.notice])
  | adopt {s answer t} : Adopted early b s answer t → Adopt.Adopted s → Adopt.Reported b answer t →
      Delivered b early together .adopt (observation t.tasks [answer])
  | pair {p r} : Collected early together b p r → Pair.Collected early p → Pair.Reported b r →
      Delivered b early together .pair (observation r.state r.notices)

variable {b early together : Bool} {route : Route} {out : Observation}

theorem delivery_iff : Delivered b early together route out ↔
    DynamicOption.Load.Delivered b early together route out := by
  constructor
  · intro h
    cases h with
    | direct run ok => exact .direct (ModuleImportComposition.direct_iff.mp run) ok
    | adopt run initial final =>
      obtain ⟨a,c⟩ := adopted_iff.mp run
      exact .adopt a initial c final
    | pair run initial final =>
      obtain ⟨a,c⟩ := collected_iff.mp run
      exact .pair a initial c final
  · intro h
    cases h with
    | direct run ok => exact .direct (ModuleImportComposition.direct_iff.mpr run) ok
    | adopt a initial c final => exact .adopt (adopted_iff.mpr ⟨a,c⟩) initial final
    | pair a initial c final => exact .pair (collected_iff.mpr ⟨a,c⟩) initial final

theorem delivered (b early together : Bool) (route : Route) :
    ∃ out, Delivered b early together route out := by
  obtain ⟨_,ok⟩ := DynamicOption.Load.delivered b early together route
  exact ⟨_,delivery_iff.mpr ok⟩

theorem Delivered.exact (run : Delivered b early together route out) :
    out = ⟨[ModuleImportSpace.result b],[],0⟩ :=
  (delivery_iff.mp run).exact

theorem Delivered.all_orders {e t : Bool} {other : Observation}
    (run : Delivered b early together route out) (run' : Delivered b e t route other) :
    out = other := run.exact.trans run'.exact.symm

theorem notice_iff (p : DynamicOption.Load.Program) (n : Values.Number) (early together : Bool) :
    Delivered (p.evaluate n) early together p.form.route ⟨[returned],[],0⟩ ↔ p.evaluate n = true :=
  delivery_iff.trans (DynamicOption.Load.once p n early together)

end JsProof.Test262.DynamicOptionComposition.Load
