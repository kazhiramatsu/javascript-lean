import FlowClassStringRawGetterTarget

/-! Snapshot the prior descriptor before creating attributes. Only an explicit configurable field writes that property. Return the new Ready together with the actual heap used by subsequent operations. -/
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

def attributes (change : Bool) : Code ObjectId :=
  (attributesPlan .throwing).bind fun i =>
  .read fun t =>
    let o := (t.node i).getD {}
    if change then
      .write (t.setNode i (o.put (key "configurable") (.fresh (.primitive (.flag true))))) (.done i)
    else .done i

theorem attributes_result (change h) :
    effect (attributes change) h = some (descriptor h change) := by
  rw [attributes,sequence,attributes_effect]
  cases change <;> rfl

def writeGetter (s : Slot) (i : ObjectId) : Code Ready :=
  .read fun h =>
    let old := (h.node i).bind (fun o => o.own s.site.key)
    (attributes s.configurable).bind fun attr =>
    (defineAt i s.site.key attr).bind fun _ =>
      .read fun u => .done ⟨i,h.nodes.length+1,u,old⟩

theorem write_iff {s i h r u} :
    Runs machine (writeGetter s i) h r u ↔
      r.owner = i ∧ r.fn = h.nodes.length+1 ∧
      r.prior = (h.node i).bind (fun o => o.own s.site.key) ∧
      Runs machine (defineAt i s.site.key (descriptor h s.configurable).1)
        (descriptor h s.configurable).2 () r.heap ∧ u = r.heap := by
  rw [writeGetter,Runs.read_iff,Flow.Linear.joined]
  constructor
  · rintro ⟨attr,t,alloc,exec⟩
    obtain ⟨_,_,done,read⟩ := Runs.bind_iff.mp exec
    rw [attributes_result] at alloc
    have same := Option.some.inj alloc
    rw [Runs.read_iff] at read
    cases read
    exact ⟨rfl,rfl,rfl,by rw [same]; exact done,rfl⟩
  rintro ⟨rfl,fn,prior,write,rfl⟩
  refine ⟨_,_,(attributes_result s.configurable h).trans (congrArg some (Prod.eta _).symm),
    Runs.bind_iff.mpr ⟨_,_,write,?_⟩⟩
  rw [Runs.read_iff,Runs.done_iff]
  cases r
  dsimp only at *
  rw [fn,prior]
  exact ⟨rfl,rfl⟩

def setup (name : String) (s : Slot) : Code Ready :=
  (reference 34 (key "Object") 41).bind fun _ =>
  (reference 41 (key "defineProperty") 42).bind fun _ =>
  (targetPlan name s.site).bind (writeGetter s)

theorem setup_iff {name s h r t} :
    Runs machine (setup name s) h r t ↔ Defined h name s r ∧ t = r.heap := by
  rw [setup,Runs.bind_iff]
  constructor
  · rintro ⟨_,a,object,body⟩
    obtain ⟨_,b,method,rest⟩ := Runs.bind_iff.mp body
    obtain ⟨i,u,target,write⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,fn,prior,done,last⟩ := write_iff.mp write
    exact ⟨⟨a,b,u,reference_iff.mp object,reference_iff.mp method,target_iff.mp target,fn,prior,
      keyed _ _,installed_iff.mp done⟩,last⟩
  rintro ⟨⟨a,b,u,object,method,target,fn,prior,_,done⟩,rfl⟩
  exact ⟨_,_,reference_iff.mpr object,Runs.bind_iff.mpr ⟨_,_,reference_iff.mpr method,
    Runs.bind_iff.mpr ⟨_,_,target_iff.mpr target,write_iff.mpr
      ⟨rfl,fn,prior,installed_iff.mpr done,rfl⟩⟩⟩⟩

end JsProof.Test262.StringRawGetter.GetterFlow
