import FlowTypedOrdinarySteps
import FlowTypedCallbackFile
import Test262TypedCallbackExtra

/-! The ordinary string and symbol writes run before the callback checks.
Their projection preserves the prototypes and the detach bit. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackExtraComposition
open TypedCallbackExtra

def Passed (p : TypedCallbackExtra.Program) (mode : Bool) :=
  TypedArrayOrdinaryComposition.Callback TypedArrayOrdinary.start p.writes false [] ∧
    TypedCallbackComposition.Passed p.task mode

theorem passed_iff {p : TypedCallbackExtra.Program} {mode : Bool} :
    Passed p mode ↔ TypedCallbackExtra.Passed p mode :=
  ⟨fun ⟨written,calls⟩ => ⟨TypedArrayOrdinaryComposition.callback_iff.mp written,
      TypedCallbackComposition.passed_iff.mp calls⟩,
    fun ok => ⟨TypedArrayOrdinaryComposition.callback_iff.mpr ok.written,
      TypedCallbackComposition.passed_iff.mpr ok.callbacks⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackExtra.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,passed_iff.mpr x⟩⟩

theorem passBoth {raw header body : String} {ts : TypedCallbackExtra.Tokens}
    {p : TypedCallbackExtra.Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  pass_iff.mpr (TypedCallbackExtra.passBoth bind comment lex parsed ok strict)

end JsProof.Test262.TypedCallbackExtraComposition
