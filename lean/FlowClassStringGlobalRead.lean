import FlowClassStringGlobalSet
import Test262RegExpExecReuseRun

/-! Keep the ordinary Get judgment distinct from a check requiring an
    own writable enumerable non-configurable global data property. A
    returned undefined alone does not identify such a property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBoundGlobal.GlobalFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code fire fires)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open TopLevel (varProperty)

def read (k : Key) (v : V) : Code Unit :=
  (Flow.OrdinaryAccess.get fire globalId k (.object globalId) 1).bind fun out =>
    expectTrue (decide (out = .normal v))

theorem read_iff {k v h t} : Runs machine (read k v) h () t ↔
    Get getter h globalId k (.object globalId) 1 (.normal v,h) ∧ t = h := by
  rw [read,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,got,checked⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp checked
    rw [of_decide_eq_true yes] at got
    have seen := Objects.get_iff.mpr ((Flow.OrdinaryAccess.get_iff fires _ _ _ _).mp got)
    obtain ⟨d,found,hit⟩ := seen
    have same := RegExpExecReuse.preserved_read hit
    subst t
    exact ⟨⟨d,found,hit⟩,rfl⟩
  rintro ⟨hit,same⟩
  subst t
  exact ⟨_,_,(Flow.OrdinaryAccess.get_iff fires _ _ _ _).mpr
    (Objects.get_iff.mp hit),(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def matchesSlot (k : Key) (v : V) : Code Unit :=
  (Flow.OrdinaryAccess.lookup globalId k 1).bind fun result =>
    expectTrue (decide (result = some ⟨globalId,varProperty v⟩))

theorem matches_iff {k v h t} : Runs machine (matchesSlot k v) h () t ↔
    search h globalId k 1 = some (some ⟨globalId,varProperty v⟩) ∧ t = h := by
  rw [matchesSlot,Runs.bind_iff]
  constructor
  · rintro ⟨hit,u,found,checked⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp checked
    rw [Flow.OrdinaryAccess.lookup_iff,of_decide_eq_true yes] at found
    dsimp only at found
    cases eq : search h globalId k 1 <;> rw [eq] at found <;> cases found
    exact ⟨rfl,rfl⟩
  rintro ⟨hit,same⟩
  subst t
  refine ⟨some ⟨globalId,varProperty v⟩,h,?_,(Confirms.test ..).run.mpr
    ⟨decide_eq_true rfl,rfl⟩⟩
  rw [Flow.OrdinaryAccess.lookup_iff]
  dsimp only
  rw [hit]
  rfl

theorem exact_read {k v h t} :
    Runs machine ((matchesSlot k v).bind fun _ => read k v) h () t ↔
      search h globalId k 1 = some (some ⟨globalId,varProperty v⟩) ∧ t = h := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,u,checked,seen⟩
    obtain ⟨hit,rfl⟩ := matches_iff.mp checked
    exact ⟨hit,(read_iff.mp seen).2⟩
  rintro ⟨hit,same⟩
  subst t
  exact ⟨(),h,matches_iff.mpr ⟨hit,rfl⟩,
    read_iff.mpr ⟨⟨_,search_iff.mpr hit,.data⟩,rfl⟩⟩

end JsProof.Test262.StringBoundGlobal.GlobalFlow
