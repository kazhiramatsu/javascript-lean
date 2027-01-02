import FlowResizeProbeChecked

/-! The staged source identifies each case. Every constructor and
both byte orders have the same two-call execution obligation. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeProbe
open IteratorSearch (Case)
open TypedArrayFamily (visits_iff)

def Passed (xs : List Case) :=
  xs ≠ [] ∧ ∀ c ∈ xs, ∀ le enabled, TypedArrayFamily.Visits
    (fun e => ∃ before after, Checked c le e before after) (ForOf.Resize.constructors enabled)

theorem passed_iff {xs : List Case} : Passed xs ↔ TypedRABProbe.Passed xs := by
  constructor
  · rintro ⟨valid,roster⟩
    refine ⟨valid,fun c m le enabled => visits_iff.mpr ?_⟩
    intro e included
    obtain ⟨b,d,h⟩ := visits_iff.mp (roster c m le enabled) e included
    exact ⟨b,d,checked_iff.mp h⟩
  · intro old
    refine ⟨old.present,fun c m le enabled => visits_iff.mpr ?_⟩
    intro e included
    obtain ⟨b,d,h⟩ := visits_iff.mp (old.roster c m le enabled) e included
    exact ⟨b,d,checked_iff.mpr h⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source cases, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABProbe.read true cases source ∧ Passed cases

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABProbe.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,h,c,lex,ok⟩ => ⟨pre,src,items,h,c,lex,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABProbe.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABProbe.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeProbe
