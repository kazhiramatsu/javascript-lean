import FlowResizeStableBorrowed

/-! Keep the original lexical chunks and helper mode for both
borrowed Array callback templates. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeStable

def Passed (mode : Bool) (p : IteratorStable.Script) :=
  p.declarations.Nodup ∧ ResizeSequence.Executed (lens (IteratorStable.context mode p)) p

theorem passed_iff {mode : Bool} {p : IteratorStable.Script} :
    Passed mode p ↔ IteratorStable.Passed mode p :=
  ⟨fun ⟨distinct,run⟩ => ⟨distinct,ResizeSequence.executed_iff.mp run⟩,
    fun h => ⟨h.unique,ResizeSequence.executed_iff.mpr h.executed⟩⟩

def Pass (mode strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells IteratorStable.read true items source ∧
    IteratorStable.Staged.grouped items = some p ∧ Passed mode p

theorem pass_iff {mode strict : Bool} {effective : String} :
    Pass mode strict effective ↔ IteratorStable.Staged.Pass mode strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {mode : Bool} {src pre source : String} (cert : IteratorStable.Staged.Certificate mode source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass mode strict (script strict src) :=
  pass_iff.mpr (IteratorStable.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeStable
