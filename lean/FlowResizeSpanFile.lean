import FlowResizeSpanRun

/-! The staged selector retains all decoded pieces, in both byte
orders and across all enabled helper rosters. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeSpan
open TypedArrayFamily (Visits visits_iff)
open Objects.TypedArrays (Element)
open TypedRABSpan (Piece)
variable {c : Piece} {le : Bool} {e : Element} {p : TypedRABSpan.Program}

def Ran (c : Piece) (le : Bool) (e : Element) :=
  ∃ bytes b t, Call c e le bytes b t

theorem ran_iff : Ran c le e ↔ TypedRABSpan.Ran c le e :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => call_iff

def Passed (p : TypedRABSpan.Program) :=
  p.cases ≠ [] ∧ ∀ c ∈ p.cases, ∀ le enabled, Visits (Ran c le) (ForOf.Resize.constructors enabled)

theorem passed_iff : Passed p ↔ TypedRABSpan.Passed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ =>
      ⟨fun h => visits_iff.mpr fun e m => ran_iff.mp (visits_iff.mp h e m),
       fun h => visits_iff.mpr fun e m => ran_iff.mpr (visits_iff.mp h e m)⟩)

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSpan.read true items source ∧
    TypedRABSpan.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABSpan.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABSpan.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABSpan.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSpan
