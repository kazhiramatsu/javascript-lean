import FlowClassRegExpFlagsObserve

/-! A fixed error layout suffices for constructor observation. A
    synthetic heap with an own constructor shows the limit of the
    converse. This says nothing about reachability from source. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlags.AggregateFlow
open Objects
open Values (Text Datum)
open RegExpFlags (Flag)
open Flow.Linear (machine sequence emit fetch insist expectTrue effect_of_implements Confirms)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open StringFlags (accessor prototype)
open PrimitiveHome (key)
open Flow.OrdinaryAccess (get_iff)
open Flow.Linear renaming effect → eval

def ownConstructor : World :=
  let holder : Object :=
    { properties := [(key "constructor",BoxedBrand.link 5)] }
  ⟨[holder,{},{},{},{},{}],{}⟩

theorem classifier_sufficient {result h expected}
    (ok : observe (result,h) expected = true) :
    Flow.Runs machine (expect result expected) h () h :=
  expect_iff.mpr ⟨observed ok,rfl⟩

theorem own_constructor :
    Get getter ownConstructor 0 (key "constructor") (.object 0) 2
      (.normal (.object 5),ownConstructor) :=
  ⟨some ⟨0,BoxedBrand.link 5⟩,.own rfl rfl,.data⟩

theorem separated :
    let error := Objects.Completion.throwValue (.object 0)
    observe (error,ownConstructor) .harness = false ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (expect error .harness) ownConstructor)
      (Flow.VM.start (.done ()) ownConstructor) := by
  refine ⟨decide_eq_false ?_,Flow.VM.execution_iff.mpr
    (expect_iff.mpr ⟨.harness rfl own_constructor,rfl⟩)⟩
  rintro ⟨_,eq⟩
  cases eq

end JsProof.Test262.RegexpFlags.AggregateFlow
