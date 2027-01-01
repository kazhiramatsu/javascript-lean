import FlowClassPrivateEnter
import Test262ClassPrivateMembersSetter

/-! The private setter assigns its argument to the public backing property.
    The slot lookup precedes the public write. This binding is valid only
    for the setter body installed by classPrivateMembers. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateMembers.MemberFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V)
open Flow (Runs)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff lift atomic)

def store (id : ObjectId) (d : Datum) : ProgramStep Unit :=
  fetch (fun h => search h id backing h.nodes.length) fun
  | none => normal (lift fun h => writeData h backing (.primitive d) (.object id))
      fun success => expect success true
  | some _ => .blocked "inherited or existing backing property"

variable {h t : World} {a : Address} {v : Datum}

theorem store_iff {id} : Runs machine (store id v) h () t ↔ Stored h id v t := by
  rw [store,fetch_iff]
  constructor
  · rintro ⟨hit,found,rest⟩
    cases hit with
    | some => cases rest
    | none =>
      obtain ⟨_,_,written,last⟩ := normal_iff.mp rest
      obtain ⟨rfl,rfl⟩ := expect_iff.mp last
      exact ⟨search_iff.mpr found,writeData_iff.mpr ((atomic _).mp written)⟩
  · rintro ⟨missing,committed⟩
    exact ⟨_,missing.run,normal_iff.mpr
      ⟨_,_,(atomic _).mpr (writeData_iff.mp committed),expect_iff.mpr ⟨rfl,rfl⟩⟩⟩

def setter (a : Address) (value : Datum) : ProgramStep Datum :=
  fetch (fun h => Classes.findSlot h a) fun
    | .setter _ => (store a.receiver value).bind fun _ => .done value
    | _ => .blocked "expected a private setter"

theorem setter_iff {id result} (hit : Classes.findSlot h a = some (.setter id)) :
    Runs machine (setter a v) h result t ↔ Stored h a.receiver v t ∧ result = v := by
  rw [setter,fetch,Runs.read_iff,hit,choose,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,store,last⟩
    cases last
    exact ⟨store_iff.mp store,rfl⟩
  · rintro ⟨written,rfl⟩
    exact ⟨_,_,store_iff.mpr written,.done⟩

theorem setter_dispatch {id} (hit : Classes.findSlot h a = some (.setter id)) :
    Runs machine (setter a v) h v t ↔
      Classes.privateWrite ClassPrivateMembers.setter h a v = some (.normal v,t) := by
  rw [setter_iff hit,ClassPrivateMembers.setter_iff hit,and_iff_left rfl]

theorem setter_frame {id out} (hit : Classes.findSlot h a = some (.setter id))
    (ok : Runs machine (setter a v) h out t) :
    out = v ∧ t.extra = h.extra ∧ (∀ b, Classes.findSlot t b = Classes.findSlot h b) ∧
      ∀ calls, Objects.Set calls h a.receiver backing (.primitive v) (.object a.receiver)
        h.nodes.length (.normal true,t) := by
  obtain ⟨did,eq⟩ := (setter_iff hit).mp ok
  exact ⟨eq,did.frame.1,did.kept,did.set⟩

end JsProof.Test262.ClassPrivateMembers.MemberFlow
