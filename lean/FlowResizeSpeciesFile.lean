import FlowResizeSpeciesExecute
import FlowResizeSpeciesCross

/-! Keep the helper loop and the single cross-width check distinct
under the exact original fragment partition and both script modes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSpecies (family selected marked completed factory superCall after)
open TypedRABSlice (current verdict output)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedResizeComposition (adjust adjust_iff)
variable {bytes : Nat} {d : Bool}
open TypedRABSpecies (Piece)
open TypedArrayFamily (Visits visits_iff)

def Ran : Piece → Prop
  | .loop p => ∀ le enabled,
    Visits (fun e => ∃ b t, Executed p e le b t) (ForOf.Resize.constructors enabled)
  | .half p => ∀ le, ∃ h t, Partial p le h t

theorem ran_iff {x : Piece} : Ran x ↔ TypedRABSpecies.Ran x := by
  cases x with
  | loop p =>
    refine forall_congr' fun _ => forall_congr' fun _ => ?_
    rw [visits_iff, visits_iff]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun _ => exists_congr fun _ => executed_iff
  | half p => exact forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ => partial_iff

def Passed (p : TypedRABSpecies.Program) := p.cases ≠ [] ∧ ∀ c ∈ p.cases, Ran c

theorem passed_iff {p : TypedRABSpecies.Program} : Passed p ↔ TypedRABSpecies.Passed p :=
  and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => ran_iff)

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABSpecies.read true items source ∧
    TypedRABSpecies.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABSpecies.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABSpecies.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABSpecies.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeSpecies
