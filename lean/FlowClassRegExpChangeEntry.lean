import FlowClassRegExpChangePort

/-! The freshly allocated identity is rejected if its slot already exists.
    The construction plan owns a private flag table until it returns. -/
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

def build (ctor : Bool) (x : Literal) : Plan ObjectId :=
  (constructor ctor).bind fun _ => .read fun m =>
    (isolate (realm m) (createPlan language x)).bind fun
      | ((p,i),u) =>
        if (m.slots i).isNone then
          .write (m.install i ⟨x.pattern,x.flags,p⟩ u.heap) (.done i)
        else .blocked "conflicting regexp slot"

theorem build_iff {ctor x i} : Runs machine (build ctor x) m i t ↔
    allocate m ctor x = some (i,t) := by
  rw [build,Runs.bind_iff,allocate]
  constructor
  · rintro ⟨_,w,ready,rest⟩
    obtain ⟨checkedCtor,eq⟩ := constructor_iff.mp ready
    subst w
    have prior : (!ctor || RegExpModifier.ctorName.check m.heap) = true := by
      cases ctor
      · rfl
      exact checked.mpr (checkedCtor rfl)
    rw [ite_eq_left prior]
    rw [Runs.read_iff,Runs.bind_iff] at rest
    obtain ⟨⟨⟨p,j⟩,u⟩,u2,made,last⟩ := rest
    obtain ⟨ran,same⟩ := Flow.Linear.isolate_iff.mp made
    subst u2
    rw [create_iff.mp ran]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    dsimp only at last
    cases slot : (m.slots j).isNone <;> rw [slot] at last
    · cases last
    rw [ite_eq_left rfl,Runs.write_iff] at last
    cases last; rfl
  intro hit
  by_cases path : (!ctor || RegExpModifier.ctorName.check m.heap) = true
  · rw [ite_eq_left path] at hit
    obtain ⟨⟨p,j,u⟩,made,done⟩ := Assign.bind_some_iff.mp hit
    dsimp only at done
    have ready : Runs machine (constructor ctor) m () m := by
      refine constructor_iff.mpr ⟨fun yes => ?_,rfl⟩
      rw [yes] at path
      exact checked.mp path
    cases slot : (m.slots j).isNone <;> rw [slot] at done
    · cases done
    cases done
    refine ⟨_,_,ready,.read (.bind (Flow.Linear.isolate_iff.mpr ⟨create_iff.mpr made,rfl⟩) ?_)⟩
    dsimp only
    rw [ite_eq_left slot]
    exact .write .done
  rw [ite_eq_right path] at hit
  cases hit

end JsProof.Test262.RegExpRecompile.ChangeFlow
