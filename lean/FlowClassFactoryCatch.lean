import FlowClassFactoryCall
import FlowClassStringAbruptCatch
import FlowClassStringChainObserve

/-! Interpret a result using the existing local catch scope or the normal assertion and its method-dependent room condition. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch insist expectTrue Confirms)
open StringScripts (World State codec)
open StringScripts.StringFlow (V OutcomeCode)
open StringCalls (lastMethod)
open StringAbrupt (site)

def catchScope (p : Program) (g : StringCaught.Guard) : StringAbrupt.Program :=
  ⟨p.build.declarations,none,p.method,p.call,g.result,g.binder,g.expected⟩

def normal (m : StringCalls.Method) (test : StringCalls.Test) (d : Values.Datum)
    (events : List Strings.Event) : Flow.Linear.Code World Unit :=
  (expectTrue (test.check d)).bind fun _ =>
    if m = lastMethod then expectTrue (StringCalls.hasRoom events) else .done ()

theorem normal_iff {m test d events h t} :
    Runs machine (normal m test d events) h () t ↔
      test.Holds d ∧ (m = lastMethod → StringCalls.Room events) ∧ t = h := by
  rw [normal,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,cmp,room⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp cmp
    refine ⟨StringCalls.CallFlow.test_iff.mp yes,?_⟩
    by_cases eq : m = lastMethod
    · rw [ite_eq_left eq] at room
      obtain ⟨safe,rfl⟩ := (Confirms.test ..).run.mp room
      exact ⟨fun _ => StringCalls.has_room safe,rfl⟩
    rw [ite_eq_right eq] at room
    cases room
    exact ⟨fun bad => False.elim (eq bad),rfl⟩
  rintro ⟨yes,safe,rfl⟩
  refine ⟨(),_,(Confirms.test ..).run.mpr ⟨StringCalls.CallFlow.test_iff.mpr yes,rfl⟩,?_⟩
  by_cases eq : m = lastMethod
  · rw [ite_eq_left eq]
    exact (Confirms.test ..).run.mpr ⟨StringCalls.CallFlow.room_iff.mpr (safe eq),rfl⟩
  rw [ite_eq_right eq]
  exact .done

end JsProof.Test262.StringFactory.FactoryFlow
