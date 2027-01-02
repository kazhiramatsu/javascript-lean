import FlowClassRegExpAttributeField

/-! Read Object.defineProperty from the current heap. Conversion sees
    the newly installed method table. Require the original target on return
    and preserve the literal registry across public flag overrides. -/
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

def lookup (ks : List RegExpMatch.Lookup) : ScriptCode Unit := heap.embed (path ks)

theorem lookup_iff {ks x y} : Runs machine (lookup ks) x () y ↔
    RegExpMatch.Resolved x.heap ks ∧ y = x := by
  constructor
  · intro ran
    obtain ⟨u,seen,rfl⟩ := heap.frame.mp ran
    obtain ⟨ok,rfl⟩ := (path_effect ..).run.mp seen
    exact ⟨resolves.mp ok,rfl⟩
  rintro ⟨steps,rfl⟩
  exact heap.frame.mpr ⟨y.heap,(path_effect ..).run.mpr ⟨resolves.mpr steps,rfl⟩,rfl⟩

def applyField (y : Frame) (i : ObjectId) (k : Key) (j : ObjectId) : Code Unit :=
  (Flow.DescriptorEffect.define .object (hooks y) (RegExpNamed.NamedFlow.read y) 3
    (.object i) k (.object j)).bind fun result =>
    expectTrue (decide (result = .normal (.object i)))

theorem applied_iff {y i k j t} : Runs machine (applyField y i k j) y.heap () t ↔
    Properties.defineProperty .object (hooks y) y.heap 3 (.object i) k (.object j) =
      some (.normal (.object i),t) := by
  have call := Flow.DescriptorEffect.define_iff (hooks := hooks y)
    (RegExpNamed.NamedFlow.models y).getter .object 3 (.object i) k (.object j) (s := y.heap) (a := .normal (.object i)) (t := t)
  rw [applyField,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,ran,checked⟩
    obtain ⟨yes,rfl⟩ := (Confirms.test ..).run.mp checked
    cases of_decide_eq_true yes
    exact call.mp ran
  intro ok
  exact ⟨_,_,call.mpr ok,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def definePlan (ref : String) (k : Key) (a : Attribute) : ScriptCode Unit :=
  (lookup method).bind fun _ => .read fun x =>
  fetch (Base.id top x.heap (.named ref)) fun i =>
  (descriptorPlan a).bind fun j => .read fun y => heap.embed (applyField y i k j)

theorem literals {x a j y} (made : Described x a j y) : y.literals = x.literals := by
  obtain ⟨_,_,_,_,_,_,got,rfl⟩ := made
  cases got with
  | data | named => rfl
  | getter fresh => cases fresh; rfl

theorem define_iff {ref k a x t} :
    Runs machine (definePlan ref k a) x () t ↔ Defined x ref k a t := by
  rw [definePlan,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,seen,next⟩
    obtain ⟨resolved,rfl⟩ := lookup_iff.mp seen
    obtain ⟨i,found,rest⟩ := fetch_iff.mp (Runs.read_iff.mp next)
    obtain ⟨j,y,desc,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,call,rfl⟩ := heap.frame.mp (Runs.read_iff.mp last)
    exact ⟨resolved,i,j,y,found,descriptor_iff.mp desc,applied_iff.mp call,rfl,
      literals (y := y) (descriptor_iff.mp desc)⟩
  rintro ⟨resolved,i,j,y,found,made,call,eq,_⟩
  exact ⟨_,_,lookup_iff.mpr ⟨resolved,rfl⟩,Runs.read_iff.mpr (fetch_iff.mpr ⟨i,found,
    .bind (descriptor_iff.mpr made)
      (Runs.read_iff.mpr (heap.frame.mpr ⟨_,applied_iff.mpr call,eq.symm⟩))⟩)⟩

end JsProof.Test262.RegExpAttributes.AttributeFlow
