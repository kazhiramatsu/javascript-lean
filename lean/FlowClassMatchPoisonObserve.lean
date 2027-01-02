import FlowClassMatchPoisonSnapshot

/-! Validate the original flags and the replacement's slots independently, and require normal completion. -/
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

def observe (p : Program) (site : Site Return) (q : RegExpMatchAll.Result) : Code Unit :=
  (captured p q).bind fun _ =>
  (counterfactual site q.matcher.id p.produce.flag).bind fun _ =>
    expectTrue (!p.expectsThrow)

theorem normal_iff : normal p site q h = true ↔ Recorded p site q h := by
  refine ⟨recorded,fun ok => ?_⟩
  rw [normal,decide_eq_true ok.flags,decide_eq_true ok.pattern,decide_eq_true ok.literal,
    dormant_iff.mpr ok.poison,ok.accepted]
  rfl

theorem observed : Runs machine (observe p site q) h () t ↔ Recorded p site q h ∧ t = h := by
  constructor
  · intro run
    obtain ⟨_,_,first,tail⟩ := Runs.bind_iff.mp run
    obtain ⟨flags,pattern,literal,rfl⟩ := captured_iff.mp first
    obtain ⟨_,_,check,final⟩ := Runs.bind_iff.mp tail
    obtain ⟨seen,rfl⟩ := counterfactual_iff.mp check
    obtain ⟨accepted,rfl⟩ := (Confirms.test ..).run.mp final
    refine ⟨normal_iff.mp ?_,rfl⟩
    rw [normal,decide_eq_true flags,decide_eq_true pattern,decide_eq_true literal,
      dormant_iff.mpr seen,accepted]
    rfl
  rintro ⟨ok,rfl⟩
  exact .bind (captured_iff.mpr ⟨ok.flags,ok.pattern,ok.literal,rfl⟩)
    (.bind (counterfactual_iff.mpr ⟨ok.poison,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨by rw [ok.accepted];rfl,rfl⟩))

end JsProof.Test262.RegExpMatchPoison.PoisonFlow
