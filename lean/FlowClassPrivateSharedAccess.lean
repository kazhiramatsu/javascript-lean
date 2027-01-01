import FlowClassPrivateObserve
import Test262ClassPrivateSharedAccess

/-! Private slot lookup, invocation of an exposed method, and getter
    dispatch. Prototype lookup selects code, never a new receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateShared.SharedFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open ClassPrivateMembers (Observed)
open ClassPrivateMembers.MemberFlow (visible visible_iff publicRead public_iff)
open Flow (Runs)
open Flow.ObjectEffect (normal normal_iff)

def slotValue (a : Classes.Address) (v : V) : ProgramStep Unit :=
  fetch (fun h => Classes.findSlot h a) fun slot =>
  choose (value slot) fun actual => expect actual v

theorem slot_iff (a v) : Claim (slotValue a v) (fun h => Direct h a v) := by
  intro h t
  rw [slotValue,fetch_iff]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨_,read,last⟩ := choose_iff.mp more
    obtain ⟨rfl,rfl⟩ := expect_iff.mp last
    exact ⟨⟨_,found,read⟩,rfl⟩
  · rintro ⟨⟨_,found,read⟩,rfl⟩
    exact ⟨_,found,choose_iff.mpr ⟨_,read,expect_iff.mpr ⟨rfl,rfl⟩⟩⟩

def readBody (fn i : ObjectId) (v : V) : ProgramStep Unit :=
  fetch (fun h => Classes.lookup fn h.extra.functions) fun c =>
  match c.body with
  | ⟨none,.read .self label⟩ => slotValue ⟨i,c.owner,label⟩ v
  | _ => .blocked "not a private read"

theorem body_iff (fn i v) : Claim (readBody fn i v) (fun h => code h fn i = some v) := by
  intro h t
  dsimp only
  rw [readBody,fetch_iff,code_iff]
  constructor
  · rintro ⟨c,bound,more⟩
    split at more
    · rename_i lbl right
      obtain ⟨read,rfl⟩ := (slot_iff ..).mp more
      exact ⟨⟨c,lbl,bound,right,read⟩,rfl⟩
    · cases more
  · rintro ⟨⟨c,lbl,bound,right,read⟩,rfl⟩
    exact ⟨_,bound,by rw [right];exact (slot_iff ..).mpr ⟨read,rfl⟩⟩

def getter (i : ObjectId) (k : Key) (v : V) : ProgramStep Unit :=
  fetch (fun h => search h i k h.nodes.length) fun hit =>
  match hit with
  | some ⟨_,.accessor (some fn) ..⟩ => readBody fn i v
  | _ => .blocked "missing class getter"

theorem getter_iff (i k v) : Claim (getter i k v) (fun h => Via h i k v) := by
  intro h t
  rw [getter,fetch_iff]
  constructor
  · rintro ⟨_,found,more⟩
    split at more
    · obtain ⟨seen,rfl⟩ := (body_iff ..).mp more
      exact ⟨⟨_,_,_,_,_,search_iff.mpr found,seen⟩,rfl⟩
    · cases more
  · rintro ⟨⟨_,_,_,_,_,found,seen⟩,rfl⟩
    exact ⟨_,found.run,(body_iff ..).mpr ⟨seen,rfl⟩⟩

theorem receiver {i k v h t} (run : Runs machine (getter i k v) h () t)
    (other : Calls Classes.Memory) :
    Get (dispatch other) h i k (.object i) h.nodes.length (.normal v,t) := by
  obtain ⟨ok,rfl⟩ := (getter_iff ..).mp run
  exact ok.get other

def exposedRead (i : ObjectId) (v : V) : ProgramStep Unit :=
  fetch (fun h => Classes.publicMethod h i "getPrivateMethod") fun fn => readBody fn i v

theorem exposed_iff (i v) : Claim (exposedRead i v) (fun h => Exposed h i v) := by
  intro h t
  rw [exposedRead,fetch_iff]
  constructor
  · rintro ⟨_,found,more⟩
    obtain ⟨seen,rfl⟩ := (body_iff ..).mp more
    exact ⟨⟨_,found,seen⟩,rfl⟩
  · rintro ⟨⟨_,found,seen⟩,rfl⟩
    exact ⟨_,found,(body_iff ..).mpr ⟨seen,rfl⟩⟩


end JsProof.Test262.ClassPrivateShared.SharedFlow
