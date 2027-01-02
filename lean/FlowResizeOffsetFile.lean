import FlowResizeOffsetRun

/-! The two returned lengths follow from the restored witnesses.
They need no extra premise in the VM judgment. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeOffset
open TypedRABOffset (Tokens lexAll parse verify restore)
variable {p : TypedRABOffset.Program}

structure Checked (p : TypedRABOffset.Program) : Prop where
  tracked : Cycle p p.initial none p.tracked
  fixed : Cycle p (restore p p.initial) (some p.count) p.fixed

theorem lengths (ok : Checked p) :
    p.tracked.length = p.capacity - p.offset ∧ p.fixed.length = 0 :=
  ⟨length ok.tracked.result,length ok.fixed.result⟩

theorem checked_iff : Checked p ↔ TypedRABOffset.Passed p :=
  ⟨fun h => ⟨cycle_iff.mp h.tracked,cycle_iff.mp h.fixed,lengths h⟩,
   fun h => ⟨cycle_iff.mpr h.tracked,cycle_iff.mpr h.fixed⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABOffset.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABOffset.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeOffset
