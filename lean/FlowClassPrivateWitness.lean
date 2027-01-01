import FlowClassCall

/-! Read-only observations can be sequenced in the class VM without
    changing any heap, private slot or suspended activation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Runs)

def Claim (op : ProgramStep Unit) (P : Store → Prop) : Prop :=
  ∀ {h t}, Runs machine op h () t ↔ P h ∧ h = t

def witness (P : Store → Prop) [DecidablePred P] : ProgramStep Unit :=
  .read fun h => if P h then .done () else .blocked "class observation failed"

def both (one two : ProgramStep Unit) : ProgramStep Unit :=
  one.bind fun _ => two

variable {one two : ProgramStep Unit} {P Q : Store → Prop}

theorem witness_iff (P : Store → Prop) [DecidablePred P] :
    Claim (witness P) P := by
  intro h t
  rw [witness,Runs.read_iff]
  split
  · rename_i ok
    rw [Runs.done_iff,and_iff_right rfl,and_iff_right ok]
  · rename_i no
    exact ⟨fun bad => (by cases bad),fun x => False.elim (no x.1)⟩

theorem both_iff (left : Claim one P) (right : Claim two Q) :
    Claim (both one two) (fun h => P h ∧ Q h) := by
  intro h t
  rw [both,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨p,rfl⟩ := left.mp first
    obtain ⟨q,rfl⟩ := right.mp last
    exact ⟨⟨p,q⟩,rfl⟩
  · rintro ⟨⟨p,q⟩,rfl⟩
    exact ⟨_,_,left.mpr ⟨p,rfl⟩,right.mpr ⟨q,rfl⟩⟩

theorem claim_bind {α : Type} {k : Unit → ProgramStep α} {h t a}
    (checked : Claim one P) :
    Runs machine (one.bind k) h a t ↔ P h ∧ Runs machine (k ()) h a t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    obtain ⟨p,rfl⟩ := checked.mp first
    exact ⟨p,last⟩
  · rintro ⟨p,ran⟩
    exact ⟨_,_,checked.mpr ⟨p,rfl⟩,ran⟩

theorem fetch_iff {α β : Type} {f : Store → Option α} {k : α → ProgramStep β}
    {h t b} :
    Runs machine (fetch f k) h b t ↔ ∃ a, f h = some a ∧ Runs machine (k a) h b t :=
  Runs.read_iff.trans choose_iff

def expect {α : Type} [DecidableEq α] (value : α) (want : α) : ProgramStep Unit :=
  if value = want then .done () else .blocked "unexpected class property"

theorem expect_iff {α : Type} [DecidableEq α] {value want : α} {h t} :
    Runs machine (expect value want) h () t ↔ value = want ∧ h = t := by
  rw [expect]
  split
  · rename_i eq
    rw [Runs.done_iff,and_iff_right rfl,and_iff_right eq]
  · rename_i diff
    exact ⟨fun bad => (by cases bad),fun x => False.elim (diff x.1)⟩

end JsProof.Test262.Classes.ClassFlow
