import FlowClassPrivateEvalRead
import Test262ClassPrivateEvalField

/-! Define the public field only after the initializer's private access.
    A final ordinary read is performed in that new heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.PrivateEval.DirectFlow
open Values Objects FreshFlow
open Flow (Runs)

def install (id : ObjectId) (key : String) (v : Datum) : FreshFlow.Task Unit :=
  defineProperty id key (.fresh (.primitive v)) ()

theorem install_iff {id key v s t} :
    Runs machine (install id key v) s () t ↔
      ∃ h, define s.heap id key (.fresh (.primitive v)) = some h ∧ {s with heap := h} = t := by
  rw [install,define_iff]
  constructor
  · intro ok
    obtain ⟨_,made,last⟩ := PrivateEval.splitBind ok
    cases last
    exact ⟨_,made,rfl⟩
  · rintro ⟨h,made,rfl⟩
    dsimp only
    rw [made]
    rfl

def field (f : PrivateEval.Initializer) : FreshFlow.Task (List PrivateEval.Event) :=
  (build none [] none ⟨[f.slot],none⟩).bind fun info =>
  (create info).bind fun id =>
  (result (f.activation info id) f.thenRead).bind fun v =>
  (install id f.field v).bind fun _ =>
  (member id f.field).bind fun actual =>
    if actual = .primitive f.expect then .done [.same f.expect f.expect]
    else .blocked "unexpected initialized field"

theorem field_iff {f out} :
    (∃ t, Runs machine (field f) {} out t) ↔ f.Passed out := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,start,rest⟩ := Runs.bind_iff.mp ran
    have initialized := (build_iff _ _ _ _).mp start
    obtain ⟨_,_,made,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,_,did,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨⟨⟩,_,put,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,write,rfl⟩ := install_iff.mp put
    obtain ⟨_,read,last⟩ := member_bind.mp rest
    split at last
    · rename_i eq
      cases eq
      cases last
      exact ⟨_,_,_,_,_,_,_,initialized,(Fresh.lexical initialized).2.2.1,create_spec.mp made,
        result_iff.mp did,write,read,rfl⟩
    · cases last
  · rintro ⟨info,initial,id,ready,val,next,h,built,_,made,ok,put,read,rfl⟩
    refine ⟨{next with heap := h},Runs.bind_iff.mpr
      ⟨_,_,(build_iff _ _ _ _).mpr built,Runs.bind_iff.mpr
        ⟨_,_,create_spec.mpr made,Runs.bind_iff.mpr ⟨_,_,result_iff.mpr ok,
          Runs.bind_iff.mpr ⟨(),_,install_iff.mpr ⟨_,put,rfl⟩,
            member_bind.mpr ⟨_,read,?_⟩⟩⟩⟩⟩⟩
    rw [ite_eq_left rfl]
    exact .done

end JsProof.Test262.Classes.PrivateEval.DirectFlow
