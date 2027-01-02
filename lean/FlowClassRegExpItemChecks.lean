import FlowClassRegExpInspect
import Test262RegExpItemsCheck

/-! Array assertions shared by matching and splitting. Check object
    presence independently of field values and inspect own properties
    without falling back to inherited data of the same name. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpItems.ItemFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open RegExpMatch.AccessFlow (path_effect resolves)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def existsAt (i : ObjectId) : Code Unit := .read fun h => expectTrue (h.node i).isSome

theorem exists_effect (i h) : Confirms h (existsAt i) (h.node i).isSome := Confirms.test ..

theorem present {i} {h : World} (ok : RegExpArrayResult.Classified 1 i h) : (h.node i).isSome = true := by
  obtain ⟨_,_,_,_,_,_,_,yes⟩ := ok
  cases (Arrays.isArray_sound yes).1 with
  | array hit => rw [hit]; rfl
  | proxy hit _ chain => cases chain

def goal (i : ObjectId) : Goal → Code Unit
  | .brand => RegExpMatch.AccessFlow.path brandPath
  | .nonNull => .done ()
  | .missing k =>
    (RegExpMatch.AccessFlow.path ownPath).bind fun _ =>
      .read fun h => fetch (h.node i) fun o => expectTrue (o.own k).isNone
  | .value k d => sample i k d

theorem goal_effect (i g h) : Confirms h (goal i g) (inspect h i g) := by
  cases g with
  | brand => exact path_effect ..
  | nonNull => rfl
  | missing k =>
    apply (path_effect ..).conj
    rw [Confirms,effect]
    cases h.node i with
    | none => rfl
    | some o => exact Confirms.test h (o.own k).isNone
  | value => exact sample_effect ..

theorem accepted {h i g} (ok : Observed h i g) : inspect h i g = true := by
  cases g with
  | brand => exact resolves.mpr ok.1
  | nonNull => rfl
  | missing k =>
    obtain ⟨seen,o,hit,absent⟩ := ok
    rw [inspect,resolves.mpr seen,hit]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,show (o.own k).isNone = true by rw [absent]; rfl⟩
  | value => exact saw_iff.mpr ok

def goals (i : ObjectId) : List Goal → Code Unit
  | [] => .done ()
  | g::gs => (goal i g).bind fun _ => goals i gs

theorem goals_effect (i gs h) : Confirms h (goals i gs) (gs.all (inspect h i)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact (goal_effect i g h).conj ih

theorem goals_iff {h i gs t} (valid : RegExpArrayResult.Classified 1 i h) :
    Runs machine (goals i gs) h () t ↔ (∀ g ∈ gs, Observed h i g) ∧ t = h := by
  rw [(goals_effect ..).run]
  refine ⟨fun ⟨ok,same⟩ => ⟨every valid ok,same⟩,?_⟩
  rintro ⟨all,rfl⟩
  refine ⟨?_,rfl⟩
  induction gs with
  | nil => rfl
  | cons first more ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨accepted (all first (.head _)),ih (fun g mem => all g (.tail _ mem))⟩

end JsProof.Test262.RegExpItems.ItemFlow
