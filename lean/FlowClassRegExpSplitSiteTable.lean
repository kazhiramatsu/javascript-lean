import FlowClassRegExpSplitSiteChange

/-! Clone a native splitter only with a parsed source. An explicitly
    installed throwing constructor instead receives a fresh object and
    the transformed sticky flags. Date.now never reaches either route. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitSpecies.SiteFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open RegExpMatch.SpeciesFlow (constructorFunction closure_effect)
open RegExpResult.ResultFlow (assign_iff create_iff)
open RegExpArray.ArrayFlow (create)
open RegExpSplitSite (onHolder onReceiver)
open RegExpIterator (functionPrototype)
open SpeciesConstructor (ctorKey)
open Values (Text)

open Flow.Effect (Implements)
open StringFlags.FlagFlow (constructorTable constructor_models supplied supplied_models)
open RegExpProtocol.ProtocolFlow (base base_models)
open StringMatchIterator (ctor builtinExec)
open RegExpMatch.SpeciesFlow (fail fails)

def construct (s : Site) (n : Mark) (c i : ObjectId) (f : Text) :
    OutcomeCode RegExpMatchAll.Matcher :=
  if c = ctor then
    fetch s.code fun p =>
      Flow.PatternConstruction.clone (constructorTable s.scope) (s.native p i) i f
  else if n = some c then RegExpMatch.SpeciesFlow.invoke c () fail i f
  else .blocked "unregistered constructor"

theorem constructed (s n c i f) :
    Implements machine (construct s n c i f) (fun h => s.construct n h c i f) := by
  intro h out t
  dsimp only [construct,Site.construct]
  by_cases native : c = ctor
  · rw [ite_eq_left native,ite_eq_left native]
    cases s.code with
    | none => exact Implements.blocked _
    | some p =>
      exact Flow.PatternConstruction.clone_iff
        (ops := s.native p i) (constructor_models s.scope _ _) i f
  rw [ite_eq_right native,ite_eq_right native]
  by_cases active : n = some c
  · rw [ite_eq_left active,ite_eq_left active]
    exact RegExpMatch.SpeciesFlow.invoke_iff (eval := RegExpMatchError.build) fails c () i f
  rw [ite_eq_right active,ite_eq_right active]
  exact Implements.blocked _

def table (s : Site) (n : Mark) : Flow.SplitSchedule.Table State Empty Empty :=
  ⟨supplied s.scope (construct s n),
   fun r => Flow.PatternProtocol.install (base []) (RegExpThrow.ops [])
     (fun i => s.code.bind fun p => p.code r i) builtinExec,
   fun _ => fire⟩

theorem models (s : Site) (n : Mark) :
    Flow.SplitSchedule.Valid machine (table s n) (s.ops n) := by
  have realm := supplied_models (scope := s.scope) (extra := n)
    (invoke := s.construct n) (constructed s n)
  exact ⟨⟨realm.convert,realm.getter,realm.construct⟩,
    fun r => Flow.PatternProtocol.installed (base_models [])
      (fun i => s.code.bind fun p => p.code r i) builtinExec,fun _ => fires⟩

end JsProof.Test262.RegExpSplitSpecies.SiteFlow
