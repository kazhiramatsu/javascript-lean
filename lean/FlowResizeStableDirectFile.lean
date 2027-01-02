import FlowResizeStableDirect

/-! The direct typed-array templates share the byte-backed command
sequence but have an independent entry gate and callback path. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeStable.DirectFile

def Passed (mode : Bool) (p : TypedRABStable.Script) :=
  p.declarations.Nodup ∧ ResizeSequence.Executed (directLens (TypedRABStable.context mode p)) p

theorem passed_iff {mode : Bool} {p : TypedRABStable.Script} :
    Passed mode p ↔ TypedRABStable.Passed mode p :=
  ⟨fun ⟨distinct,run⟩ => ⟨distinct,ResizeSequence.executed_iff.mp run⟩,
    fun h => ⟨h.unique,ResizeSequence.executed_iff.mpr h.executed⟩⟩

def Pass (mode strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABStable.read true items source ∧
    TypedRABStable.Staged.grouped items = some p ∧ Passed mode p

theorem pass_iff {mode strict : Bool} {effective : String} :
    Pass mode strict effective ↔ TypedRABStable.Staged.Pass mode strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {mode : Bool} {src pre source : String} (cert : TypedRABStable.Staged.Certificate mode source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass mode strict (script strict src) :=
  pass_iff.mpr (TypedRABStable.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeStable.DirectFile
