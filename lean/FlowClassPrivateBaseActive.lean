import FlowClassPrivateBaseBrand
import FlowClassPrivateFieldsHolder
import Test262ClassPrivateBaseCatch

/-! Each query uses a real branded receiver to run the check method.
    The attempted field operation targets a different input. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateBase.BaseFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.Effect (Implements)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {p : Program} {q : Query} {a : Address}
open ClassPrivateFields.FieldFlow (methodOwner owner_iff)

def activate (p : Program) : ProgramStep Address :=
  normal (make 4 "C") fun i =>
  (methodOwner i "method").bind fun owner =>
  let a := addr i owner
  (witness fun h => Classes.findSlot h a =
    some (.field (.number (.ofNat p.stored)))).bind fun _ => .done a

theorem active_iff : Flow.Runs machine (activate p) h a t ↔ Active p h a t := by
  rw [activate,normal_iff]
  constructor
  · rintro ⟨_,_,made,more⟩
    obtain ⟨_,_,resolved,more⟩ := Flow.Runs.bind_iff.mp more
    obtain ⟨_,_,fn,code,rfl,rfl⟩ := owner_iff.mp resolved
    obtain ⟨present,last⟩ := (claim_bind (witness_iff _)).mp more
    cases last
    exact ⟨(make_iff ..).mp made,⟨_,_,fn,code,rfl⟩,rfl,present⟩
  · cases a with
    | mk i owner label =>
      rintro ⟨made,⟨_,_,fn,code,bound⟩,eq,present⟩
      change label = "p" at eq
      subst label
      exact ⟨_,_,(make_iff ..).mpr made,Flow.Runs.bind_iff.mpr
        ⟨_,_,owner_iff.mpr ⟨_,_,fn,code,bound,rfl⟩,(claim_bind (witness_iff _)).mpr
          ⟨present,.done ..⟩⟩⟩

def increment (n : Nat) : ProgramStep Nat :=
  choose (inc n) .done

theorem increment_iff {n k} :
    Flow.Runs machine (increment n) h k t ↔ Increments n k ∧ h = t := by
  rw [increment,choose_iff,← inc_iff]
  constructor
  · rintro ⟨_,step,last⟩
    cases last
    exact ⟨step,rfl⟩
  · rintro ⟨step,rfl⟩
    exact ⟨_,step,.done ..⟩

end JsProof.Test262.ClassPrivateBase.BaseFlow
