import FlowClassRegExpChangeStable

/-! Read the accessor and each requested flag on the current receiver. -/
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

open StringFlags.FlagFlow (handler handles)

def flagRead (i : ObjectId) (q : Original) : Code Unit :=
  (Flow.FlagSchedule.access (handler (scope i q)) StringFlags.accessor 3 i
    Strings.Protocol.flags).bind fun result =>
      expectTrue (decide (result = .normal (.primitive (.text (codes q)))))

theorem flags_iff {i q h} :
    Runs machine (flagRead i q) m.heap () h ↔ ReadsFlags m i q ∧ h = m.heap := by
  rw [flagRead,Runs.bind_iff]
  constructor
  · rintro ⟨_,t,ran,last⟩
    obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp last
    rw [of_decide_eq_true same] at ran
    have seen := RegExpFlags.access_iff.mp
      ((Flow.FlagSchedule.access_iff (handles (scope i q)) ..).mp ran)
    have kept : h = m.heap := stable_access seen
    rw [kept] at seen
    exact ⟨seen,kept⟩
  rintro ⟨seen,rfl⟩
  exact ⟨_,_,(Flow.FlagSchedule.access_iff (handles (scope i q)) ..).mpr
    (RegExpFlags.access_iff.mpr seen),(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def view (i : ObjectId) (q : Original) : Projection → Code Unit
  | .source => lookupSource i
  | .flags => flagRead i q
  | .display => (RegExpMatch.AccessFlow.check (display i)).bind fun _ =>
      (lookupSource i).bind fun _ => flagRead i q

theorem view_iff {i p k h} (slot : m.slots i = some p) :
    Runs machine (view i (original p) k) m.heap () h ↔ Saw m i (original p) k ∧ h = m.heap := by
  cases k with
  | source =>
    rw [view,source_iff slot]
    exact ⟨fun ⟨seen,eq⟩ => ⟨.source seen,eq⟩,
      fun ⟨seen,eq⟩ => by cases seen; exact ⟨by assumption,eq⟩⟩
  | flags =>
    rw [view,flags_iff]
    exact ⟨fun ⟨seen,eq⟩ => ⟨.flags seen,eq⟩,
      fun ⟨seen,eq⟩ => by cases seen; exact ⟨by assumption,eq⟩⟩
  | display =>
    rw [view,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,first,rest⟩
      obtain ⟨method,rfl⟩ := (check_effect ..).run.mp first
      obtain ⟨_,_,read,last⟩ := Runs.bind_iff.mp rest
      obtain ⟨src,rfl⟩ := (source_iff slot).mp read
      obtain ⟨flags,rfl⟩ := flags_iff.mp last
      exact ⟨.display (checked.mp method) src flags,rfl⟩
    rintro ⟨seen,rfl⟩
    cases seen with
    | display method src flags =>
      exact ⟨_,_,(check_effect ..).run.mpr ⟨checked.mpr method,rfl⟩,.bind
        ((source_iff slot).mpr ⟨src,rfl⟩) (flags_iff.mpr ⟨flags,rfl⟩)⟩

end JsProof.Test262.RegExpRecompile.ChangeFlow
