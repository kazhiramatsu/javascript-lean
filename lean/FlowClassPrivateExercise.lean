import FlowClassPrivateSetter
import Test262ClassPrivateMembersExercise

/-! Invoke the getter or method through ClassFlow, or perform the modeled
    private setter and check the public property in its new heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateMembers.MemberFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V)
open Flow (Runs)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {p : Program} {a : Address} {h t : World} {arg : Option Datum}
  {want : Datum}

def ask (op : Operation Datum) (want : Datum) : ProgramStep Unit :=
  normal op fun value => expect value want

theorem ask_iff {op} :
    Runs machine (ask op want) h () t ↔ Runs machine op h (.normal want) t := by
  rw [ask,normal_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨rfl,rfl⟩ := expect_iff.mp last
    exact ran
  · exact fun ran => ⟨_,_,ran,expect_iff.mpr ⟨rfl,rfl⟩⟩

def exercise (m : Member) (a : Address) (arg : Option Datum) (want : Datum) : ProgramStep Unit :=
  match m,arg with
  | .getter _,none => ask (readSlot 4 a) want
  | .method _,none => ask (callSlot 4 a .undef) want
  | .setter,some d =>
    (setter a d).bind fun x =>
    (expect x d).bind fun _ => publicRead a.receiver backing .read (.primitive want)
  | _,_ => .blocked "wrong private member arguments"

theorem exercise_iff (entry : Installed p a h) :
    Runs machine (exercise p.member a arg want) h () t ↔
      Performed p.member h a arg want t := by
  have matchOld := ClassPrivateMembers.exercise_iff (arg := arg) (expected := want)
    (t := t) entry
  obtain ⟨_,_,slot,_⟩ := entry.member
  cases member : p.member with
  | getter | method =>
    rw [member] at matchOld
    cases arg with
    | none =>
      rw [← matchOld,exercise,ClassPrivateMembers.exercise,ClassPrivateMembers.ask_iff,ask_iff]
      first | exact read_slot (calls 4) _ | exact call_slot (calls 4) _ _
    | some => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | setter =>
    rw [member,Member.slot] at slot
    cases arg with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
    | some value =>
      rw [exercise,Runs.bind_iff,Performed]
      constructor
      · rintro ⟨_,_,first,rest⟩
        obtain ⟨done,rfl⟩ := (setter_iff slot).mp first
        obtain ⟨⟨⟩,_,eq,last⟩ := Runs.bind_iff.mp rest
        cases (expect_iff.mp eq).2
        obtain ⟨read,rfl⟩ := (public_iff ..).mp last
        exact ⟨done,read⟩
      · rintro ⟨written,read⟩
        exact ⟨_,_,(setter_iff slot).mpr ⟨written,rfl⟩,Runs.bind_iff.mpr
          ⟨_,_,expect_iff.mpr ⟨rfl,rfl⟩,(public_iff ..).mpr ⟨read,rfl⟩⟩⟩

end JsProof.Test262.ClassPrivateMembers.MemberFlow
