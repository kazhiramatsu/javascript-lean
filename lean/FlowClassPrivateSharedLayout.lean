import FlowClassPrivateObserve
import FlowClassLayout
import Test262ClassPrivateSharedInstall

/-! Allocate one private function with its name and length properties,
    then publish the separate public methods and accessors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

variable {s t : World} {site : Site} {id : ObjectId} {d : Design}

def newCode (d : Design) (owner : ObjectId) : ProgramStep ObjectId :=
  if d.titleOnly then .action (fun h => some (h.allocate d.metadata)) "allocate named function"
  else
    let creator := if d.generator then Classes.allocateGenerator owner (generated d.body)
      else Classes.allocateCode owner (returned d.body)
    (.action (fun h => some (creator h)) "allocate class code" : ProgramStep ObjectId).bind
      fun fn => .read fun h => .write (h.setNode fn d.metadata) (.done fn)

theorem newCode_iff {owner} :
    Runs machine (newCode d owner) s id t ↔ d.allocate owner s = (id,t) := by
  rw [newCode,Design.allocate]
  split
  · rw [Runs.action_iff,Option.some.injEq]
  · rw [allocate_step,Runs.read_iff,Runs.write_iff,Runs.done_iff]
    cases d.generator <;> rw [pair_iff] <;> rfl

def publish (site : Site) (stat : Bool) (name label : String) (getter : Bool) : ProgramStep Unit :=
  (.action (fun h => some (Classes.allocateCode site.owner {result := .read .self label} h))
      "allocate exposed method" : ProgramStep ObjectId).bind fun fn =>
  let desc := if getter then Descriptor.accessor (some fn) none false true
    else .data (.object fn) true false true
  commit (fun h => Classes.define h (if stat then site.owner else site.proto) name desc) ()

theorem publish_iff {stat name label getter} :
    Runs machine (publish site stat name label getter) s () t ↔
      site.publish s stat name label getter = some t := by
  rw [publish,allocate_step,commit_iff]
  constructor
  · intro ok
    obtain ⟨_,done,last⟩ := GeneratorMeta.unpack ok
    cases last
    exact done
  · intro done
    apply GeneratorMeta.repack done
    rfl

def expose (d : Design) (site : Site) : ProgramStep Unit :=
  if d.titleOnly then publish site d.stat "getPrivateMethod" d.label false
  else
    let extra := if d.fields then publish site false "bGetter" "b" true else .done ()
    extra.bind fun _ => publish site false "ref" d.label true

theorem expose_iff : Runs machine (expose d site) s () t ↔ d.expose site s = some t := by
  rw [expose,Design.expose]
  split
  · rw [publish_iff]
  · cases d.fields with
    | false => exact publish_iff
    | true =>
      rw [Runs.bind_iff]
      constructor
      · rintro ⟨⟨⟩,_,first,last⟩
        exact GeneratorMeta.repack (publish_iff.mp first) (publish_iff.mp last)
      · intro ok
        obtain ⟨_,first,last⟩ := GeneratorMeta.unpack ok
        exact ⟨(),_,publish_iff.mpr first,publish_iff.mpr last⟩

end JsProof.Test262.ClassPrivateShared.SharedFlow
