import FlowResizeAtOrder

/-! Keep the stable tape and the conversion-time shrink scenarios
separate. Each constructor visit receives a fresh initial heap. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeAt.Typed

def Passed : TypedRABAt.Program → Prop
  | .calls xs => xs ≠ [] ∧ ∀ le enabled, DataViewFlow.Trace
      (batch typed le enabled xs) () () ()
  | .actions tape => ResizeSequence.Executed (directLens tape.setup.views) tape

theorem passed_iff {p : TypedRABAt.Program} : Passed p ↔ TypedRABAt.Passed p := by
  cases p with
  | calls => exact and_congr Iff.rfl (batch_iff (step:=typed) (success:=TypedRABAt.Ordered) typed_iff)
  | actions => exact ResizeSequence.executed_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABAt.read true items source ∧
    TypedRABAt.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABAt.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABAt.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABAt.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeAt.Typed
