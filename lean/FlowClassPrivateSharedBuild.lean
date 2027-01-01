import FlowClassPrivateSharedLayout
import FlowClassInitialize
import Test262ClassPrivateSharedTitle

/-! One class evaluation creates the lexical owner, a method and the
    public access points. Every construction reuses the installed layer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

def build (d : Design) : ProgramStep Site :=
  (connect none).bind fun cls =>
  (newCode d cls.ctor).bind fun fn =>
  let site : Site := ⟨cls.ctor,cls.proto,fn⟩
  (expose d site).bind fun _ =>
  .read fun h => .write (d.install site h)
    (normal (layer 4 site.owner (d.staticLayer site)) fun _ => .done site)

theorem build_iff {d site t} : Runs machine (build d) Classes.empty site t ↔ Built d site t := by
  rw [build,Runs.bind_iff]
  constructor
  · rintro ⟨cls,_,linked,more⟩
    obtain ⟨_,_,allocated,more⟩ := Runs.bind_iff.mp more
    obtain ⟨⟨⟩,_,published,more⟩ := Runs.bind_iff.mp more
    obtain ⟨⟨⟩,_,initialized,last⟩ := normal_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp more))
    cases last
    exact ⟨_,_,_,_,(connect_iff _).mp linked,rfl,rfl,newCode_iff.mp allocated,
      expose_iff.mp published,(layer_iff ..).mp initialized⟩
  · cases site with
    | mk owner proto fn =>
      rintro ⟨cls,_,_,_,linked,ownerEq,protoEq,allocated,published,initialized⟩
      change cls.ctor = owner at ownerEq
      change cls.proto = proto at protoEq
      subst owner proto
      exact ⟨_,_,(connect_iff _).mpr linked,Runs.bind_iff.mpr
        ⟨_,_,newCode_iff.mpr allocated,Runs.bind_iff.mpr ⟨(),_,expose_iff.mpr published,
          Runs.read_iff.mpr (Runs.write_iff.mpr (normal_iff.mpr
            ⟨(),_,(layer_iff ..).mpr initialized,.done ..⟩))⟩⟩⟩

def instanceOfC : ProgramStep ObjectId := normal (make 4 "C") .done

theorem instance_iff {h i t} : Runs machine instanceOfC h i t ↔ construct h = some (i,t) := by
  rw [instanceOfC,construct_iff,normal_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    cases last
    exact (make_iff ..).mp ran
  · intro ran
    exact ⟨_,_,(make_iff ..).mpr ran,.done ..⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow
