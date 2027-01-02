import FlowClassRegExpKindQuery
import FlowSeries

/-! Each observation operates on the shared heap and leaves it unchanged. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpKind.KindFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms fetch)
open StringFlags (Realm)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpModifier (Source Entered entered)
open StringScripts.StringFlow (Code allocate)
open RegExpMatch.AccessFlow (check check_effect checked path path_effect resolves)
open PrimitiveDispatch (Mode capable fresh)
open RegExpInvalid (harnessName)

open StringScripts (World)


def inspectPlan (r : Frame) : Query → Code Unit
  | .typeName s =>
    expectTrue (decide (IntrinsicType.typeOf r.caps.callable (.object r.id) = .primitive (.text s)))
  | .constructorIs x => path (ctorPath r x)
  | .instanceOf x b => instanceTest r x b
  | .isPrototypeOf x b => protoTest r x b

theorem inspect_iff {r q t} : Runs machine (inspectPlan r q) r.heap () t ↔
    Observed r q ∧ t = r.heap := by
  cases q with
  | typeName =>
    rw [inspectPlan,(Confirms.test ..).run]
    constructor
    · exact fun ⟨ok,eq⟩ => ⟨.typeName (of_decide_eq_true ok),eq⟩
    rintro ⟨cert,eq⟩
    cases cert with | typeName hit => exact ⟨decide_eq_true hit,eq⟩
  | constructorIs =>
    rw [inspectPlan,(path_effect ..).run,resolves]
    constructor
    · exact fun ⟨ok,eq⟩ => ⟨.constructorIs ok,eq⟩
    rintro ⟨cert,eq⟩
    cases cert with | constructorIs hit => exact ⟨hit,eq⟩
  | instanceOf => exact instance_iff
  | isPrototypeOf => exact proto_iff

def Trace (r : Frame) (qs : List Query) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile (inspectPlan r) qs) r.heap)
    (Flow.VM.start (.done ()) t)

theorem trace_iff {r qs t} : Trace r qs t ↔ Observations r qs ∧ t = r.heap := by
  rw [Trace,Flow.VM.execution_iff]
  induction qs with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun h => ⟨.nil,h.symm⟩,fun h => h.2.symm⟩
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,more⟩
      obtain ⟨first,rfl⟩ := inspect_iff.mp one
      obtain ⟨last,eq⟩ := ih.mp more
      exact ⟨.cons first last,eq⟩
    rintro ⟨all,eq⟩
    cases all with | cons a b => exact ⟨_,inspect_iff.mpr ⟨a,rfl⟩,ih.mpr ⟨b,eq⟩⟩

theorem append {r first rest t} : Trace r (first ++ rest) t ↔
    Trace r first r.heap ∧ Trace r rest t := by
  rw [Trace,Flow.Series.trace_append]
  constructor
  · rintro ⟨_,one,two⟩
    cases (trace_iff.mp one).2
    exact ⟨one,two⟩
  exact fun ⟨a,b⟩ => ⟨_,a,b⟩

end JsProof.Test262.RegExpKind.KindFlow
