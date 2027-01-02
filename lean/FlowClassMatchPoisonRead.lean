import FlowClassMatchPoisonDefine

/-! A separate derivation reads the supplied getter and checks the thrown object's constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchPoison.PoisonFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence isolate expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate_effect)
open RegExpMatch (Site Literal)
open RegExpMatch.SpeciesFlow (Handler Handles startWith register direct Returned returned_iff)
open RegExpMatchAll (Matcher)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringFlags.FlagFlow (definePlan define_effect)
open RegExpFlags (Flag)
open RegExpCoercion.CoerceFlow (native native_iff)
open RegExpMatchError.ErrorFlow (expect expect_iff)
variable {p : Program} {site : Site Return} {h t : World} {i : ObjectId}
  {f : Flag} {q : RegExpMatchAll.Result}

def probe (site : Site Return) (i : ObjectId) (f : Flag) : Code Unit :=
  (Flow.OrdinaryAccess.get (native site.realm.scope) i f.key (.object i) 3).bind fun
  | .throwValue e => expect true (.throwValue e)
  | _ => .blocked "expected a throwing accessor"

theorem probe_iff : (∃ t, Runs machine (probe site i f) h () t) ↔ Dormant site h i f := by
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨out,u,got,rest⟩ := Runs.bind_iff.mp run
    cases out with
    | normal | typeError => cases rest
    | throwValue e =>
      exact ⟨e,u,t,Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff (native_iff _) ..).mp got),
        expect_iff.mp rest⟩
  rintro ⟨e,u,t,got,seen⟩
  exact ⟨t,.bind ((Flow.OrdinaryAccess.get_iff (native_iff _) ..).mpr
    (Objects.get_iff.mp got)) (expect_iff.mpr seen)⟩

theorem dormant_iff : (dormant site h i f).isSome = true ↔ Dormant site h i f := by
  constructor
  · cases hit : dormant site h i f with
    | none => intro no;cases no
    | some => exact fun _ => would_throw hit
  rintro ⟨e,u,t,got,seen⟩
  rw [dormant,Objects.get_iff.mp got]
  cases seen with
  | raised checked =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,StringIterationError.matchesError]
    rw [StringMutation.read_iff.mpr checked]
    rfl

end JsProof.Test262.RegExpMatchPoison.PoisonFlow
