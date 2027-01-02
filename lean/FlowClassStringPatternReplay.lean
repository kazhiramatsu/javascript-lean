import FlowClassStringPatternCall

/-! The call relation is exact even outside the matching loop. This
    direction is used to relate a VM walk to the concrete checker,
    including its returned heap instead of just an acceptance bit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

theorem invoke_exact {m r h arg out} :
    invoke m r h arg = some out ↔ Invoked m r h arg out := by
  refine ⟨invoked,?_⟩
  rintro ⟨read,ran⟩
  rw [invoke.eq_def,checked.mpr read]
  cases m with
  | search => exact Objects.RegExpQuery.run_iff.mpr ran
  | matching => exact Objects.RegExpMatches.run_iff.mpr ran

theorem source_exact {h d s t} :
    source h d = some (.normal s,t) ↔ Source h d s t := by
  refine ⟨sourced,?_⟩
  rintro (⟨rfl,rfl,rfl⟩|⟨ne,converted⟩)
  · rfl
  rw [source,ite_eq_right ne]
  exact Strings.coerce_iff.mpr converted

theorem fallback_exact {m h recv d out} :
    fallback m h recv d = some out ↔ Fallback m h recv d out := by
  refine ⟨fellBack,?_⟩
  rintro ⟨s,t,p,u,pat,r,v,converted,src,parsed,made,ran⟩
  have first : Strings.toText operations h recv = some (.normal s,t) := Strings.coerce_iff.mpr converted
  rw [fallback,first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [source_exact.mpr src]
  dsimp only [Option.bind_some]
  rw [parsed_iff.mpr parsed]
  dsimp only [Option.bind_some]
  rw [made.ran]
  exact invoke_exact.mpr ran

theorem perform_exact {m prior h recv p out} :
    perform m prior h recv p = some out ↔ Performed m prior h recv p out := by
  refine ⟨performed,?_⟩
  intro proof
  cases proof with
  | literal made ran =>
    rw [perform,made.ran]
    exact invoke_exact.mpr ran
  | localVar saved ran =>
    rw [perform,saved]
    exact invoke_exact.mpr ran
  | primitive fallback | declared _ fallback => exact fallback_exact.mpr fallback

theorem lookup_exact {m : Method} {h v t} :
    m.lookup h v = some (.normal (.object m.owner),t) ↔ Selected m h v t := by
  refine ⟨selected,?_⟩
  rintro ⟨i,rfl|⟨s,rfl,rfl⟩,read⟩ <;> exact Objects.get_iff.mp read

theorem call_exact {m f h p v t} : call m f h p = some (v,t) ↔ Called m f h p v t := by
  refine ⟨called,?_⟩
  rintro ⟨u,read,ran⟩
  rw [call,lookup_exact.mpr read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [show (guard (decide (m.owner = m.owner)) : Option Unit) = some () by
    rw [decide_eq_true rfl]; rfl]
  dsimp only [Option.bind_some]
  rw [perform_exact.mpr ran]
  rfl

end JsProof.Test262.StringPattern.PatternFlow
