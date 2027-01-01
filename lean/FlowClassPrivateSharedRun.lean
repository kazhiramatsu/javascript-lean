import FlowClassPrivateSharedMeasure
import FlowClassPrivateSharedTitle
import Test262ClassPrivateSharedRun

/-! Construct two instances in succession and compare function identities
    on the heap produced by the second installation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

variable {s : Script} {site : Site} {h t : World} {i : ObjectId}

def create (s : Script) (site : Site) :=
  instanceOfC.bind fun i =>
  (inspect s site i).bind fun _ =>
  (measure true site i s.body s.inside).bind fun _ => .done i

theorem create_iff : Runs machine (create s site) h i t ↔ Created s site h i t := by
  rw [create,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,built,more⟩
    obtain ⟨observed,rest⟩ := (claim_bind (inspect_iff ..)).mp more
    obtain ⟨⟨⟩,_,seen,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨_,construct_iff.mp (instance_iff.mp built),observed,measure_iff.mp seen⟩
  · rintro ⟨_,built,observed,seen⟩
    exact ⟨_,_,instance_iff.mpr (construct_iff.mpr built),
      (claim_bind (inspect_iff ..)).mpr
        ⟨observed,Runs.bind_iff.mpr ⟨(),_,measure_iff.mpr seen,.done ..⟩⟩⟩

def compareBoth (s : Script) (site : Site) (i j : ObjectId) : ProgramStep Unit :=
  both (witness fun _ => i ≠ j) <|
  both (witness fun h => Classes.bound h "C" = some site.owner) <|
  both (publicRead site.owner (key "prototype") .read (.object site.proto)) <|
  both (visible site.proto s.ownProto) <|
  both (visible site.owner s.ownClass) <|
  both (visible i s.ownFirst) <|
  both (select true site i) <|
  both (select true site j) <|
  both (select false site i) (select false site j)

theorem compare_iff (s site i j) :
    Claim (compareBoth s site i j) (fun h => Compared s site h i j) :=
  both_iff (witness_iff _) <|
  both_iff (witness_iff _) <|
  both_iff (public_iff ..) <|
  both_iff (visible_iff ..) <|
  both_iff (visible_iff ..) <|
  both_iff (visible_iff ..) <|
  both_iff (select_iff ..) <|
  both_iff (select_iff ..) <|
  both_iff (select_iff ..) (select_iff ..)

def repeated (s : Script) :=
  (build s.design).bind fun site =>
  (create s site).bind fun i =>
  (create s site).bind fun j =>
  both (compareBoth s site i j) (measure false site i s.body s.outside)

theorem repeated_iff : Runs machine (repeated s) Classes.empty () t ↔ Repeated s t := by
  rw [repeated,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,built,more⟩
    obtain ⟨_,_,first,rest⟩ := Runs.bind_iff.mp more
    obtain ⟨_,_,second,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨compared,seen⟩ := (claim_bind (compare_iff ..)).mp last
    exact ⟨_,_,_,_,_,_,build_iff.mp built,create_iff.mp first,create_iff.mp second,
      compared,measure_iff.mp seen⟩
  · rintro ⟨_,_,_,_,_,_,built,first,second,compared,seen⟩
    exact ⟨_,_,build_iff.mpr built,Runs.bind_iff.mpr
      ⟨_,_,create_iff.mpr first,Runs.bind_iff.mpr ⟨_,_,create_iff.mpr second,
        (claim_bind (compare_iff ..)).mpr ⟨compared,measure_iff.mpr seen⟩⟩⟩⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow
