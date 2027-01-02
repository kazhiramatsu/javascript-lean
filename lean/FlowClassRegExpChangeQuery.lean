import FlowClassRegExpChangeLock

/-! Read the current matcher slot at the point of the call, including
    after a failed reset. Do not reuse the original source expression. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpRecompile.ChangeFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Cell effect sequence fetch isolate expectTrue Confirms)
open Flow.Recompile (Same storage)
open StringScripts (State World getter)
open StringScripts.StringFlow (Code V fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpSetSite (Literal)
open RegExpSetSite.SiteFlow (createPlan create_iff reconstruct)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open Objects.RegExpRecompile (Exit)
variable {m n t : Machine}

def fetchSlot (i : ObjectId) : Plan Parsed :=
  .read fun m => fetch (m.slots i) .done

theorem fetch_iff {i p} : Runs machine (fetchSlot i) m p t ↔
    m.slots i = some p ∧ t = m := by
  rw [fetchSlot,Runs.read_iff]
  cases m.slots i with
  | none => exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  | some slot =>
    constructor
    · intro ran; cases ran; exact ⟨rfl,rfl⟩
    rintro ⟨eq,rfl⟩; cases eq; exact .done

def inspectPlan (i : ObjectId) (q : RegExpCell.Query) : Plan Unit :=
  (fetchSlot i).bind fun p =>
    storage.embed (RegExpCell.CellFlow.query RegExpCell.CellFlow.engine p.matcher i q)

theorem inspect_iff {i q} :
    Runs machine (inspectPlan i q) m () t ↔ Inspected m i q t := by
  rw [inspectPlan,Runs.bind_iff]
  constructor
  · rintro ⟨p,_,first,later⟩
    obtain ⟨hit,rfl⟩ := fetch_iff.mp first
    obtain ⟨ran,slots⟩ := heap_iff.mp later
    exact ⟨p,hit,(RegExpCell.CellFlow.query_iff supports).mp ran,slots⟩
  rintro ⟨p,hit,ran,slots⟩
  exact ⟨p,_,fetch_iff.mpr ⟨hit,rfl⟩,heap_iff.mpr
    ⟨(RegExpCell.CellFlow.query_iff supports).mpr ran,slots⟩⟩

theorem inspected_iff {i q} :
    Runs machine (inspectPlan i q) m () t ↔ inspect m i q = some t := by
  rw [inspect_iff]
  refine ⟨?_,inspected⟩
  rintro ⟨p,slot,seen,slots⟩
  rw [inspect,slot]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [RegExpCell.CellFlow.inspected_iff.mpr seen]
  dsimp only [Option.bind_some]
  rw [← slots]
  rfl

theorem inspect_again (eq : Same m n) {i q} (hit : Inspected m i q t) :
    ∃ u, Runs machine (inspectPlan i q) n () u ∧ Same t u := by
  obtain ⟨p,slot,seen,slots⟩ := hit
  rw [eq.heap] at seen
  rw [eq.slot] at slot
  refine ⟨{n with heap := t.heap},inspect_iff.mpr ⟨p,slot,seen,rfl⟩,rfl,?_⟩
  rw [slots]
  exact eq.slot

end JsProof.Test262.RegExpRecompile.ChangeFlow
