import FlowClassRegExpChangePosition
import FlowClassRegExpCursorSetup

/-! Materialize an actual descriptor object before calling defineProperty.
    The heap and descriptor identity are supplied by the preceding plan. -/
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

open RegExpCursor.CursorFlow (literalFields record_effect)
open Flow.DescriptorEffect (define define_iff)
open StringFlags.FlagFlow (handler handles)

def lockDescriptor (i : ObjectId) (xs : RegExpMatch.Fields) : Code Unit :=
  (literalFields xs).bind fun d =>
    (define .object (StringFlags.hooks {}) (handler {}) 3
      (.object i) RegExpExec.lastKey (.object d)).bind fun result =>
        expectTrue (decide (result = .normal (.object i)))

def protect (i : ObjectId) (xs : RegExpMatch.Fields) : Plan Unit :=
  storage.embed (lockDescriptor i xs)

theorem protect_iff {i xs} : Runs machine (protect i xs) m () t ↔ LockedWith m i xs t := by
  rw [protect,heap_iff,lockDescriptor,Runs.bind_iff]
  constructor
  · rintro ⟨⟨d,h,item,call⟩,slots⟩
    rw [Flow.Linear.runs_iff,record_effect] at item
    obtain ⟨_,_,_,_,fresh,_⟩ := RegExpMatch.object_created item
    obtain ⟨_,_,ran,yes⟩ := Runs.bind_iff.mp call
    obtain ⟨same,eq⟩ := (Confirms.test ..).run.mp yes
    rw [of_decide_eq_true same,← eq] at ran
    exact ⟨_,_,item,fresh,(define_iff (hooks := StringFlags.hooks {}) (handles {}) ..).mp ran,slots⟩
  rintro ⟨d,h,made,_,changed,slots⟩
  exact ⟨⟨d,h,Flow.Linear.runs_iff.mpr ((record_effect ..).trans made),.bind
    ((define_iff (hooks := StringFlags.hooks {}) (handles {}) ..).mpr changed)
    ((Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩)⟩,slots⟩

theorem locked_iff {i xs} : Runs machine (protect i xs) m () t ↔ lockWith m i xs = some t := by
  rw [protect_iff]
  refine ⟨?_,lockedWith⟩
  rintro ⟨_,_,made,_,changed,slots⟩
  rw [lockWith,made]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [changed]
  dsimp only [Option.bind_some]
  rw [ite_eq_left rfl,← slots]

end JsProof.Test262.RegExpRecompile.ChangeFlow
