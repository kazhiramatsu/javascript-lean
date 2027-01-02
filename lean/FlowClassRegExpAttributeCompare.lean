import FlowClassRegExpAttributeSymbol

/-! The expected object is loaded only after the entire match, including
    callback and conversion effects. An abrupt match cannot provide a value
    for this identity assertion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpAttributes.AttributeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine fetch sequence Confirms expectTrue)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V allocate)
open RegExpClosures (Frame Base Body Request top localVar write read_back)
open RegExpClosures.ClosureFlow (ScriptCode heap function function_effect construct construct_iff
  value value_effect fetch_iff)
open RegExpMatch.AccessFlow (path path_effect resolves assign)
open PrimitiveHome (key)
open Values (Text)

def observe (ref : String) : Objects.Completion V → Code Unit
  | .normal v => .read fun t => expectTrue (decide (localVar t ref = some v))
  | _ => .blocked "identity requires a normal return"

theorem observed {ref out h t} : Runs machine (observe ref out) h () t ↔
    ∃ v, out = .normal v ∧ localVar h ref = some v ∧ t = h := by
  constructor
  · intro ran
    cases out with
    | normal v =>
      rw [observe,Runs.read_iff] at ran
      obtain ⟨ok,eq⟩ := (Confirms.test ..).run.mp ran
      exact ⟨v,rfl,of_decide_eq_true ok,eq⟩
    | _ => cases ran
  rintro ⟨v,rfl,yes,rfl⟩
  exact Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩)

def comparePlan (r : Request) (ref : String) : ScriptCode Unit :=
  .read fun x => fetch (Base.id top x.heap (.named r.name)) fun i => heap.embed <|
  (path (r.path label i)).bind fun _ =>
  (value top r.input).bind fun a => .read fun h =>
    (RegExpNamed.NamedFlow.request {x with heap := h} i a).bind (observe ref)

theorem compared_iff {x r ref y} :
    Runs machine (comparePlan r ref) x () y ↔ Same x r ref y := by
  rw [comparePlan,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨i,found,inside⟩
    obtain ⟨_,group,rfl⟩ := heap.frame.mp inside
    obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp group
    obtain ⟨ready,rfl⟩ := (path_effect ..).run.mp seen
    obtain ⟨a,h,eval,call⟩ := Runs.bind_iff.mp rest
    obtain ⟨out,t,called,same⟩ := Runs.bind_iff.mp (Runs.read_iff.mp call)
    obtain ⟨v,rfl,eq,rfl⟩ := observed.mp same
    rw [Flow.Linear.runs_iff,value_effect] at eval
    exact ⟨i,a,h,v,_,found,resolves.mp ready,eval,RegExpNamed.NamedFlow.implemented.mp called,eq,rfl⟩
  rintro ⟨i,a,h,v,t,found,ready,eval,called,eq,rfl⟩
  refine ⟨i,found,heap.frame.mpr ⟨t,.bind ((path_effect ..).run.mpr ⟨resolves.mpr ready,rfl⟩)
    (Runs.bind_iff.mpr ⟨a,h,?_,Runs.read_iff.mpr
      (.bind (RegExpNamed.NamedFlow.implemented.mpr called) (observed.mpr ⟨v,rfl,eq,rfl⟩))⟩),rfl⟩⟩
  rw [Flow.Linear.runs_iff,value_effect]
  exact eval

end JsProof.Test262.RegExpAttributes.AttributeFlow
