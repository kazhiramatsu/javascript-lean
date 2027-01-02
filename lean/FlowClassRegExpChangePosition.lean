import FlowClassRegExpChangeInvoke

/-! Member operations edit the heap without changing the compiled slots.
    This gives a generic rule for porting them across identical heaps. -/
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

theorem heap_iff {p : Code Unit} :
    Runs machine (storage.embed p) m () t ↔
    Runs machine p m.heap () t.heap ∧ t.slots = m.slots := by
  rw [storage.frame]
  constructor
  · rintro ⟨_,hit,rfl⟩; exact ⟨hit,rfl⟩
  rintro ⟨hit,slots⟩
  exact ⟨_,hit,by change Objects.RegExpRecompile.Memory.mk t.heap m.slots = t;rw [← slots]⟩

theorem heap_again (eq : Same m n) {p : Code Unit} (hit : Runs machine (storage.embed p) m () t) :
    ∃ u, Runs machine (storage.embed p) n () u ∧ Same t u := by
  obtain ⟨ran,slots⟩ := heap_iff.mp hit
  rw [eq.heap] at ran
  refine ⟨{n with heap := t.heap},heap_iff.mpr ⟨ran,rfl⟩,rfl,?_⟩
  rw [slots]
  exact eq.slot

def positionPlan (i n : Nat) : Plan Unit :=
  storage.embed (RegExpMatch.AccessFlow.assign i RegExpExec.lastKey (.primitive (number n)))

theorem position_iff {i k} :
    Runs machine (positionPlan i k) m () t ↔ Positioned m i k t := by
  rw [positionPlan,heap_iff,RegExpCell.CellFlow.write_iff,RegExpMatch.AccessFlow.assigned]
  rfl

theorem positioned_iff {i k} :
    Runs machine (positionPlan i k) m () t ↔ position m i k = some t := by
  rw [position_iff]
  refine ⟨?_,positioned⟩
  rintro ⟨set,slots⟩
  rw [position,RegExpMatch.AccessFlow.assigned.mpr set]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← slots]
  rfl

end JsProof.Test262.RegExpRecompile.ChangeFlow
