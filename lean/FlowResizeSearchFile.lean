import FlowResizeSearchBatch

/-! Each checked fragment becomes a paired invocation. Both byte orders
and every enabled constructor roster retain the original assertion scope. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeSearch
open IteratorSearch (Case)

def Passed (xs : List Case) :=
  xs ≠ [] ∧ ∀ le enabled, Batch xs le (ForOf.Resize.constructors enabled)

theorem passed_iff {xs : List Case} : Passed xs ↔ IteratorSearch.Passed xs :=
  ⟨fun ⟨nonempty,ran⟩ => ⟨nonempty,fun c m le enabled => batch_iff.mp (ran le enabled) c m⟩,
    fun ok => ⟨ok.nonempty,fun le enabled => batch_iff.mpr fun c m => ok.loop c m le enabled⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source cases, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells IteratorSearch.read true cases source ∧ Passed cases

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ IteratorSearch.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : IteratorSearch.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (IteratorSearch.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSearch
