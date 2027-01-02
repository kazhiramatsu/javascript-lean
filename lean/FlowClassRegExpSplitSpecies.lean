import FlowClassRegExpSplitDeclare
import FlowClassRegExpCustomCall
import FlowClassRegExpCloneMethods
import Test262RegExpSplitDynamicSite

/-! The species body returns a fresh splitter or the object currently
    held in a checked binding. The latter path preserves object identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpMatch.SpeciesFlow (Handler)
open Flow.Effect (Implements)

def supply (f : Factory) : Code ObjectId :=
  match f.held with
  | none => build f.b
  | some (name,i) => .read fun h =>
    if localVar h name = some (.object i) then .done i else .blocked "changed splitter"

theorem supply_effect (f h) : effect (supply f) h = serve f h := by
  rw [supply,serve]
  cases f.held with
  | none => exact build_effect ..
  | some pair =>
    obtain ⟨name,i⟩ := pair
    dsimp only
    rw [effect]
    by_cases current : localVar h name = some (.object i)
    · rw [ite_eq_left current,ite_eq_left current]; rfl
    rw [ite_eq_right current,ite_eq_right current]
    rfl

theorem supply_iff {f h i t} : Runs machine (supply f) h i t ↔ Served f h i t := by
  rw [Flow.Linear.runs_iff,supply_effect]
  refine ⟨served,?_⟩
  intro ok
  cases ok with
  | fresh no built =>
    rw [serve,no]
    exact (build_effect _ _).symm.trans (Flow.Linear.runs_iff.mp (build_iff.mpr built))
  | shared yes read =>
    rw [serve,yes]
    exact ite_eq_left read

def supplyMatcher : Handler Factory := fun f _ _ =>
  (supply f).bind fun i => .done (.normal ⟨i,none,none⟩)

theorem supplyMatcher_iff (f self args) :
    Implements machine (supplyMatcher f self args) (fun h => provide f h self args) := by
  intro h out t
  rw [Flow.Linear.runs_iff,supplyMatcher,sequence,supply_effect]
  dsimp only [provide]
  cases serve f h <;> rfl

def construct (s : Site) (c i : ObjectId) (f : Text) :=
  if c = s.fn then RegExpMatch.SpeciesFlow.invoke s.fn s.factory supplyMatcher i f
  else .blocked "unregistered species"

theorem construct_iff (s c i f) :
    Implements machine (construct s c i f) (fun h => s.construct h c i f) := by
  intro h out t
  dsimp only [construct,Site.construct]
  by_cases correct : c = s.fn
  · rw [ite_eq_left correct,ite_eq_left correct]
    exact RegExpMatch.SpeciesFlow.invoke_iff (eval := provide) supplyMatcher_iff _ _ _ _
  rw [ite_eq_right correct,ite_eq_right correct]
  exact Implements.blocked _

def table (s : Site) : Flow.SplitSchedule.Table State Empty Empty :=
  ⟨StringFlags.FlagFlow.supplied {} (construct s),fun r => engine s.factory.b r.id,
    fun r => setHook s.factory.b r.id⟩

theorem table_valid (s) : Flow.SplitSchedule.Valid machine (table s) s.ops :=
  ⟨StringFlags.FlagFlow.supplied_models (invoke := s.construct) (construct_iff s),
    fun r => engine_models _ r.id,fun r => sets _ r.id⟩

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
