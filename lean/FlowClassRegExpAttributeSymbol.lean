import FlowClassRegExpAttributeDefine

/-! The binding must exist before reading the symbol. The type query
    follows the receiver's property path and checks callability without
    consuming a match or changing the stored position. -/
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

def symbolPlan (ref : String) : ScriptCode Unit :=
  .read fun x => fetch (localVar x.heap ref) fun _ =>
  (lookup label.name).bind fun _ => .read fun y =>
    .write {y with heap := write y.heap ref (.symbol label.symbol.id)} (.done ())

theorem symbol_iff {x ref y} : Runs machine (symbolPlan ref) x () y ↔
    (∃ old, localVar x.heap ref = some old) ∧ RegExpMatch.Resolved x.heap label.name ∧
    localVar y.heap ref = some (.symbol label.symbol.id) ∧
    y = {x with heap := write x.heap ref (.symbol label.symbol.id)} := by
  rw [symbolPlan,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨old,found,rest⟩
    obtain ⟨_,_,seen,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨ok,rfl⟩ := lookup_iff.mp seen
    cases Runs.write_iff.mp (Runs.read_iff.mp done)
    exact ⟨⟨old,found⟩,ok,read_back ..,rfl⟩
  rintro ⟨⟨old,found⟩,ok,_,rfl⟩
  exact ⟨old,found,.bind (lookup_iff.mpr ⟨ok,rfl⟩) (Runs.read_iff.mpr (Runs.write_iff.mpr .done))⟩

def presentPlan (ref : String) (expected : Text) : ScriptCode Unit :=
  .read fun x => fetch (Base.id top x.heap (.named ref)) fun i =>
    (lookup (label.path i)).bind fun _ => .read fun y =>
    (expectTrue (StringFlags.callable y.heap (.object label.index))).bind fun _ =>
     expectTrue (decide (expected = Assignments.ascii "function"))

theorem present_plan_iff {ref expected x t} : Runs machine (presentPlan ref expected) x () t ↔
    Present x ref expected ∧ t = x := by
  rw [presentPlan,Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨i,found,rest⟩
    obtain ⟨_,_,seen,check⟩ := Runs.bind_iff.mp rest
    obtain ⟨ok,rfl⟩ := lookup_iff.mp seen
    obtain ⟨_,_,test,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp check)
    obtain ⟨fn,rfl⟩ := (Confirms.test ..).run.mp test
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp last
    exact ⟨⟨i,found,ok,fn,of_decide_eq_true yes⟩,rfl⟩
  rintro ⟨⟨i,found,ok,fn,yes⟩,rfl⟩
  exact ⟨i,found,.bind (lookup_iff.mpr ⟨ok,rfl⟩) (Runs.read_iff.mpr
    (.bind ((Confirms.test ..).run.mpr ⟨fn,rfl⟩)
      ((Confirms.test ..).run.mpr ⟨decide_eq_true yes,rfl⟩)))⟩

end JsProof.Test262.RegExpAttributes.AttributeFlow
