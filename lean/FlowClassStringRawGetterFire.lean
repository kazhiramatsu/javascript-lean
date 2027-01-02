import FlowClassStringRawGetterReach

/-! At the selected lookup, verify the descriptor and closure identity against the prior property. Then dispatch the getter itself. It allocates the Error object in the heap left by all earlier reads. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user raiseError)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringRaw.RawFlow (methods models resolve resolve_iff)
open StringCodes.CodesFlow (reference reference_iff)
open StringRawAssign.AssignFlow (location location_iff)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff installed_iff)
open PrimitiveHome (key)
open Values (Text)

theorem accessor (s : Slot) (fn : ObjectId) (old : Option Descriptor) :
    ∃ setter e c, s.expected fn old = .accessor (some fn) setter e c := by
  cases old with
  | none => exact ⟨_,_,_,s.created fn⟩
  | some d =>
    cases d with
    | data => exact ⟨_,_,_,s.converted fn _ _ _ _⟩
    | accessor => exact ⟨_,_,_,s.replaced fn _ _ _ _⟩

theorem present_iff {u i fn s old} :
    present u i fn s old = true ↔ Present u i fn s old := by
  constructor
  · exact found
  rintro ⟨⟨o,node,own⟩,body,_,got⟩
  have room : 0 < u.nodes.length := by
    obtain ⟨_,search,_⟩ := got
    have success := search.run
    cases size : u.nodes.length with
    | zero => rw [size] at success; cases success
    | succ => exact Nat.zero_lt_succ _
  obtain ⟨_,_,_,shape⟩ := accessor s fn old
  rw [present,node,Option.bind_some,own,body,shape]
  exact decide_eq_true ⟨rfl,rfl,room⟩

def access (i fn : ObjectId) (s : Slot) (old : Option Descriptor) :
    Code (Objects.Completion V) :=
  .read fun u =>
    insist (present u i fn s old) (methods.base.get i s.site.key)

theorem access_iff {i fn s old u reply t} :
    Runs machine (access i fn s old) u reply t ↔
      Present u i fn s old ∧ (reply,t) = raiseError u := by
  rw [access,Runs.read_iff]
  constructor
  · intro run
    by_cases valid : present u i fn s old = true
    · rw [insist,ite_eq_left valid] at run
      have seen := found valid
      exact ⟨seen,Option.some.inj (((models.base.get ..).mp run).symm.trans
        (StringRaw.read_iff.mpr seen.2.2.2))⟩
    rw [insist,ite_eq_right valid] at run
    cases run
  rintro ⟨seen,reply⟩
  rw [insist,ite_eq_left (present_iff.mpr seen),models.base.get]
  exact (StringRaw.read_iff.mpr seen.2.2.2).trans (congrArg some reply.symm)

def checked (root i fn : ObjectId) (s : Slot) (old : Option Descriptor) :
    Code (Objects.Completion V) :=
  (reachPlan root i s.site).bind fun _ => access i fn s old

theorem trigger_iff {root i fn s old h reply t} :
    Runs machine (checked root i fn s old) h reply t ↔
      ∃ u, Trigger h root i fn s old u ∧ (reply,t) = raiseError u := by
  rw [checked,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,before,last⟩
    obtain ⟨shape,eq⟩ := access_iff.mp last
    exact ⟨u,⟨reach_iff.mp before,shape⟩,eq⟩
  rintro ⟨u,trigger,eq⟩
  exact ⟨_,u,reach_iff.mpr trigger.1,access_iff.mpr ⟨trigger.2,eq⟩⟩

theorem raw_throws {root i fn s old h u} (hit : Trigger h root i fn s old u) :
    Runs machine (Flow.RawSchedule.invoke methods (.object root) [] 64) h
      (.throwValue (.object u.nodes.length)) (u.allocate (proto 6)).2 :=
  (Flow.RawSchedule.invoke_iff models ..).mpr hit.runs

end JsProof.Test262.StringRawGetter.GetterFlow
