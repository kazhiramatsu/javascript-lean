import FlowClassRegExpChangeProjection

/-! Read the left operand before allocating the comparison value. The display
    options quantify over the same renderer for both operands. -/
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
open RegExpDisplay (Original Render)
open RegExpConstructor (sourceKey)
open StringFlags (prototype)

def comparePlan (policy : Policy) (i : ObjectId) (k : Projection) (x : Literal) : Plan Unit :=
  (observe policy i k).bind fun p => (build true x).bind fun j =>
    (observe policy j k).bind fun q =>
      expectTrue (congruent (original p) (original q) k)

theorem compare_iff {policy i k x} :
    Runs machine (comparePlan policy i k x) m () t ↔
      ∃ p j q, m.slots i = some p ∧ Seen policy m i (original p) k ∧
        allocate m true x = some (j,t) ∧ t.slots j = some q ∧
        Seen policy t j (original q) k ∧ congruent (original p) (original q) k = true := by
  rw [comparePlan,Runs.bind_iff]
  constructor
  · rintro ⟨p,u,left,more⟩
    obtain ⟨hit,watch,eq⟩ := observe_iff.mp left
    subst u
    obtain ⟨j,w,call,next⟩ := Runs.bind_iff.mp more
    obtain ⟨q,v,right,last⟩ := Runs.bind_iff.mp next
    obtain ⟨slot,read,eq⟩ := observe_iff.mp right
    subst v
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨p,j,q,hit,watch,build_iff.mp call,slot,read,yes⟩
  rintro ⟨p,j,q,hit,watch,made,slot,read,yes⟩
  exact ⟨_,_,observe_iff.mpr ⟨hit,watch,rfl⟩,.bind (build_iff.mpr made) (.bind
    (observe_iff.mpr ⟨slot,read,rfl⟩) ((Confirms.test ..).run.mpr ⟨yes,rfl⟩))⟩

theorem compared_iff {i k x} :
    Runs machine (comparePlan .checked i k x) m () t ↔ compareProperty m i k x = some t := by
  rw [compare_iff]
  constructor
  · rintro ⟨p,j,q,hit,watch,made,slot,read,yes⟩
    dsimp only [Seen] at watch read
    rw [compareProperty,hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left watch,made]
    dsimp only [Option.bind_some]
    rw [slot]
    dsimp only [Option.bind_some]
    exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨read,yes⟩)
  intro checked
  obtain ⟨p,slot,rest⟩ := Assign.bind_some_iff.mp checked
  split at rest
  next left =>
    obtain ⟨⟨j,u⟩,made,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨q,right,done⟩ := Assign.bind_some_iff.mp more
    split at done
    next both =>
      cases done
      obtain ⟨path,eq⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨p,j,q,slot,left,made,right,path,eq⟩
    next => cases done
  next => cases rest

theorem comparison {i k x} (ran : Runs machine (comparePlan .observed i k x) m () t) :
    Compared m i k x t := by
  obtain ⟨p,j,q,hit,watch,made,slot,read,yes⟩ := compare_iff.mp ran
  exact ⟨p,j,q,hit,watch,allocated made,slot,read,congruent_sound yes⟩

theorem compare_again (eq : Same m n) {i k x} (seen : Compared m i k x t) :
    ∃ u, Runs machine (comparePlan .observed i k x) n () u ∧ Same t u := by
  obtain ⟨p,j,q,hit,watch,made,slot,read,yes⟩ := seen
  obtain ⟨u,alloc,after⟩ := allocate_again eq made
  exact ⟨u,compare_iff.mpr ⟨p,j,q,(eq.slot i).symm.trans hit,seen_again eq hit watch,
    alloc,(after.slot j).symm.trans slot,seen_again after slot read,congruent_iff.mpr yes⟩,after⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
