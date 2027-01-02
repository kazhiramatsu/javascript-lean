import FlowTypedRABResultInspect

/-! Preserve the staged tokenization while threading each buffer
mutation into the next map or filter call. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeResults

def Passed (p : TypedRABResult.Script) :=
  ResizeSequence.Executed (lens p.declarations p.setup.views) p

theorem passed_iff {p : TypedRABResult.Script} : Passed p ↔ TypedRABResult.Passed p :=
  ResizeSequence.executed_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABResult.read true items source ∧
    TypedRABResult.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABResult.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABResult.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABResult.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeResults
