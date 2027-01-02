import FlowClassStringPatternOpen

/-! For a primitive string the prototype is the start of the search,
    but the original primitive is still the receiver. The method
    identity check precedes construction of the pattern argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPattern.PatternFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open Values (Text Datum)
open StringScripts (State World operations)
open StringScripts.StringFlow (V Code OutcomeCode get fire fires basic basic_effect)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open RegExpProtocol (Instance)

def home : V → Option ObjectId
  | .object i => some i
  | .primitive (.text _) => some stringProto
  | _ => none

theorem home_iff {v i} :
    home v = some i ↔ v = .object i ∨ (∃ s, v = .primitive (.text s) ∧ i = stringProto) := by
  constructor
  · intro hit
    cases v with
    | object j => cases hit; exact .inl rfl
    | primitive d =>
      cases d <;> cases hit
      exact .inr ⟨_,rfl,rfl⟩
    | symbol => cases hit
  rintro (rfl|⟨s,rfl,rfl⟩) <;> rfl

def selectAt (m : Method) (recv : V) (i : ObjectId) : Code Unit :=
  (Flow.OrdinaryAccess.get fire i (PrimitiveHome.key m.name) recv 3).bind fun out =>
    expectTrue (decide (out = .normal (.object m.owner)))

theorem select_iff {m recv i h t} :
    Runs machine (selectAt m recv i) h () t ↔
      Get StringScripts.getter h i (PrimitiveHome.key m.name) recv 3
        (.normal (.object m.owner),t) := by
  rw [selectAt,Runs.bind_iff,Objects.get_iff,← Flow.OrdinaryAccess.get_iff fires]
  constructor
  · rintro ⟨out,u,read,seen⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp seen
    rw [of_decide_eq_true ok] at read
    exact read
  intro read
  exact ⟨_,_,read,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def select (m : Method) (recv : V) : Code Unit := fetch (home recv) (selectAt m recv)

theorem selected_iff {m recv h t} :
    Runs machine (select m recv) h () t ↔ Selected m h recv t := by
  rw [select]
  constructor
  · intro ran
    cases eq : home recv with
    | none => rw [eq] at ran; cases ran
    | some i =>
      rw [eq] at ran
      exact ⟨i,home_iff.mp eq,select_iff.mp ran⟩
  rintro ⟨i,home,read⟩
  rw [home_iff.mpr home]
  exact select_iff.mpr read

def request (m : Method) (f : Frame) (p : Pattern) : Code V :=
  (select m f.value).bind fun _ => require (evaluate m f.prior f.value p)

theorem request_iff {m f p h v u} :
    Runs machine (request m f p) h v u ↔ Called m f h p v u := by
  rw [request,Runs.bind_iff]
  constructor
  · rintro ⟨_,t,found,ran⟩
    exact ⟨t,selected_iff.mp found,evaluate_iff.mp (require_iff.mp ran)⟩
  rintro ⟨t,found,ran⟩
  exact ⟨(),t,selected_iff.mpr found,require_iff.mpr (evaluate_iff.mpr ran)⟩

end JsProof.Test262.StringPattern.PatternFlow
