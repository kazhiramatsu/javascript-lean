import FlowResizeLocateWitness

/-! Keep the throw annotations attached to the corresponding source
observations. The two executions share the same chunk list. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeLocate.Typed
open TypedRABLocate (Piece Script Bound)

def Passed (items : List Piece) (p : Script) :=
  Bound items p ∧ ResizeSequence.Executed (directLens p.setup.views) p.actionsOnly

theorem passed_iff {items : List Piece} {p : Script} :
    Passed items p ↔ TypedRABLocate.Passed items p :=
  ⟨fun ⟨bindings,ran⟩ => ⟨bindings,ResizeSequence.executed_iff.mp ran⟩,
    fun ok => ⟨ok.bindings,ResizeSequence.executed_iff.mpr ok.executed⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABLocate.read true items source ∧
    TypedRABLocate.grouped items = some p ∧ Passed items p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABLocate.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABLocate.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABLocate.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeLocate.Typed
