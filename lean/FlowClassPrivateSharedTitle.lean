import FlowClassPrivateSharedAccess
import FlowClassPrivateSharedBuild

/-! Title-only scripts recover the private function and read the public
    name of that very object. They never need to invoke its body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

def titleTarget (site : Site) (stat : Bool) : ProgramStep ObjectId :=
  if stat then .done site.owner else instanceOfC

theorem target_iff {site stat h i t} :
    Runs machine (titleTarget site stat) h i t ↔ target site h stat = some (i,t) := by
  rw [titleTarget,target]
  split
  · rw [Runs.done_iff,Option.some.injEq,pair_iff]
  · exact instance_iff

def titleCheck (d : Design) (site : Site) (i : ObjectId) (want : Datum) :=
  both (slotValue (site.addr i d.label) (.object site.fn)) <|
  both (exposedRead i (.object site.fn)) <|
  both (witness fun h => h.node site.fn = some d.metadata)
    (publicRead site.fn (key "name") .read (.primitive want))

theorem titleCheck_iff (d site i want) :
    Claim (titleCheck d site i want) (fun h =>
      Direct h (site.addr i d.label) (.object site.fn) ∧ Exposed h i (.object site.fn) ∧
      h.node site.fn = some d.metadata ∧ Observed h site.fn (key "name") .read (.primitive want)) :=
  both_iff (slot_iff ..) (both_iff (exposed_iff ..)
    (both_iff (witness_iff _) (public_iff ..)))

def title (stat : Bool) (kind : Flavor) (want : Datum) : ProgramStep Unit :=
  let d := Design.title stat kind
  (build d).bind fun site =>
  (titleTarget site stat).bind fun i => titleCheck d site i want

theorem title_iff {stat kind want h} :
    Runs machine (title stat kind want) Classes.empty () h ↔ Titled stat kind want h := by
  rw [title,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,built,more⟩
    obtain ⟨_,_,allocated,last⟩ := Runs.bind_iff.mp more
    obtain ⟨checked,rfl⟩ := (titleCheck_iff ..).mp last
    exact ⟨_,_,_,build_iff.mp built,target_iff.mp allocated,checked⟩
  · rintro ⟨_,_,_,built,allocated,checked⟩
    exact ⟨_,_,build_iff.mpr built,Runs.bind_iff.mpr
      ⟨_,_,target_iff.mpr allocated,(titleCheck_iff ..).mpr ⟨checked,rfl⟩⟩⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow
