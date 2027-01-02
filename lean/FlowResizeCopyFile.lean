import FlowResizeCopyPath

/-! Replay the exact parsed action lists for every typed constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeCopy
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABCopy (Scenario Action Call tracking updated written moved values layout result)
open IteratorSearch (start)
open IteratorStable (empty)
open TypedResizeComposition (snapshot snapshot_iff)
open Objects.ArrayRange (Copy)
open Values (Datum)
variable {e : Element} {le : Bool} {r : Scenario} {s u y : Buffer}
  {b t z : Block} {q : Call} {c : Copy} {p : Option Copy} {a : Action}
  {want : List Datum} {xs ys : List Action}
open TypedArrayFamily (Visits visits_iff)

def Passed (p : TypedRABCopy.Program) := p.cases ≠ [] ∧
  ∀ r ∈ p.cases, ∀ le enabled,
    Visits (Run r le) (ForOf.Resize.constructors enabled)

theorem passed_iff {p : TypedRABCopy.Program} : Passed p ↔ TypedRABCopy.Passed p := by
  refine and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_)
  rw [visits_iff,visits_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => run_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABCopy.read true items source ∧
    TypedRABCopy.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABCopy.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABCopy.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABCopy.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeCopy
