import FlowTypedCallbackLengthRun

/-! A direct factory and every selected element type must run, in both
byte orders. Even the poisoned own getter is unobservable to the loop. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackLengthComposition
open TypedCallbackLength
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open TypedCallbackComposition (Visit visit_iff calls_iff supported checked_iff)
variable {p : TypedCallbackLength.Program} {mode le : Bool} {k : Element}

def Passed (p : TypedCallbackLength.Program) (mode : Bool) :=
  p.reads = 0 ∧ ∀ half little, Visits (Visit p.task mode little .passthrough)
    (p.task.family.elements half)

theorem passed_iff : Passed p mode ↔ TypedCallbackLength.Passed p mode := by
  constructor
  · rintro ⟨zero,visits⟩
    exact ⟨Features.only_passthrough,zero,fun half little => visits_iff.mpr fun k seen =>
      completed_iff.mp (visits_iff.mp (visits half little) k seen)⟩
  · exact fun ok => ⟨ok.observations,fun half little => visits_iff.mpr fun k seen =>
      completed_iff.mpr (visits_iff.mp (ok.all half little) k seen)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackLength.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackLength.Tokens}
    {p : TypedCallbackLength.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackLength.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackLengthComposition
