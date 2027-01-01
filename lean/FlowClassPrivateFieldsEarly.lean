import FlowClassPrivateFieldsPrepare
import Test262ClassPrivateFieldsEarly

/-! Abrupt completion of a computed key bypasses the initializer, any
    subsequent field and any otherwise reachable accessor body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassPrivateFields.FieldFlow
open Values Objects Classes.ClassFlow
open GeneratorMeta (V key)
open Classes (Address)
open Flow.ObjectEffect (normal normal_iff)

variable {h t : World} {a : Address}
open Flow.ObjectEffect (next chain atomic)
variable {strict : Bool} {p : Early} {owner : ObjectId}

def action (m : Element) (i owner : ObjectId) : Operation Datum :=
  let a : Address := ⟨i,owner,m.label⟩
  match m with
  | .method => callSlot 4 a .undef
  | _ => readSlot 4 a

theorem action_iff (m : Element) (i owner : ObjectId) :
    Flow.Effect.Implements machine (action m i owner)
      (fun h => m.action CompoundPrivate.applyCode h i owner) := by
  cases m with
  | method => exact call_slot (calls 4) _ _
  | _ => exact read_slot (calls 4) _

def reference (strict : Bool) (p : Early) (owner : ObjectId) : Operation Datum :=
  next (coerce (p.base strict)) fun i => action p.member i owner

theorem reference_iff (strict p owner) :
    Flow.Effect.Implements machine (reference strict p owner)
      (fun h => p.reference strict CompoundPrivate.applyCode owner h) :=
  chain (g := fun i h => p.member.action CompoundPrivate.applyCode h i owner)
    (atomic _) (fun i => action_iff p.member i owner)

theorem aborted {α : Type}
    (entry : Flow.Runs machine (prepare p) ClassPrivateBase.standard owner h)
    (strict : Bool) (more : Datum → Operation α) :
    Flow.Runs machine (next (reference strict p owner) more) h .typeError h := by
  have bad := unbranded (prepare_iff.mp entry) strict
  exact Flow.Runs.bind_iff.mpr
    ⟨_,_,(reference_iff ..).mpr (bad.abrupt CompoundPrivate.applyCode),.done ..⟩

def early (strict : Bool) (p : Early) : ProgramStep Unit :=
  (prepare p).bind fun owner =>
  (reference strict p owner).bind (conclude .type)

theorem early_iff :
    Flow.Runs machine (early strict p) ClassPrivateBase.standard () t ↔ Stopped strict p t := by
  rw [early,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,entry,more⟩
    have made := prepare_iff.mp entry
    have bad := unbranded made strict
    obtain ⟨_,_,accessed,last⟩ := Flow.Runs.bind_iff.mp more
    cases Option.some.inj ((bad.abrupt _).symm.trans ((reference_iff ..).mp accessed))
    exact ⟨_,_,made,bad,bad.names ..,materialize_iff.mp last⟩
  · rintro ⟨_,_,entry,bad,_,caught⟩
    exact ⟨_,_,prepare_iff.mpr entry,Flow.Runs.bind_iff.mpr
      ⟨_,_,(reference_iff ..).mpr (bad.abrupt CompoundPrivate.applyCode),materialize_iff.mpr caught⟩⟩

end JsProof.Test262.ClassPrivateFields.FieldFlow
