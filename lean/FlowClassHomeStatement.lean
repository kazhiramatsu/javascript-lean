import FlowClassHomeObserve

/-! Consume the actual call before checking its result. An observer cannot change the post-call heap returned with the assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}
variable {a : Assertion} {xs ys : List Assertion} {events : List Reply} {p : Program}

def inspect (r : Ref) (i : SymbolId) (a : Assertion) : Code Output :=
  (runUse r i a.use).bind fun out => (observe out a.expected).bind fun _ => .done out

theorem inspect_iff {out} :
    Runs machine (inspect r i a) (subject r a.use) out t ↔
      Executes r a.use (out,t) ∧ Observed (out,t) a.expected := by
  rw [inspect,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,tail⟩
    obtain ⟨_,_,checked,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨seen,rfl⟩ := observe_iff.mp checked
    cases last
    exact ⟨use_iff.mp first,seen⟩
  rintro ⟨first,seen⟩
  exact ⟨out,t,use_iff.mpr first,Runs.bind_iff.mpr
    ⟨(),t,observe_iff.mpr ⟨seen,rfl⟩,.done⟩⟩

def assertion (r : Ref) (i : SymbolId) (a : Assertion) : Code Reply :=
  isolate (subject r a.use) (inspect r i a)

theorem assertion_iff {out} : Runs machine (assertion r i a) h out t ↔
    (Executes r a.use out ∧ Observed out a.expected) ∧ h = t := by
  cases out
  rw [assertion,Flow.Linear.isolate_iff,inspect_iff]

theorem holds_iff : (∃ out, Runs machine (assertion r i a) h out h) ↔ a.Holds r := by
  constructor
  · rintro ⟨out,run⟩;exact ⟨out,(assertion_iff.mp run).1⟩
  rintro ⟨out,ok⟩;exact ⟨out,assertion_iff.mpr ⟨ok,rfl⟩⟩

theorem check_iff : a.check r = true ↔ a.Holds r := by
  refine ⟨holds a,?_⟩
  rintro ⟨out,run,seen⟩
  rw [Assertion.check,executed_iff.mpr run]
  exact observation_iff.mpr seen

end JsProof.Test262.StringMethod.HomeFlow
