import FlowResizeFillRun

/-! Replay the exact parsed fill scenarios for every typed constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFill
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFill (Scenario fixed initial bigBranch)
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorStable (empty)
open IteratorSearch (start)
open IteratorResizeCallback (Memory shape)
open TypedArrayResize (format)
open GeneratorMeta (num)
variable {e : Element} {le big d : Bool} {r : Scenario} {b : Block}
open TypedArrayFamily (Visits visits_iff)

def Passed (p : TypedRABFill.Program) := p.cases ≠ [] ∧
  ∀ r ∈ p.cases, ∀ le enabled,
    Visits (Run r le) (ForOf.Resize.constructors enabled)

theorem passed_iff {p : TypedRABFill.Program} : Passed p ↔ TypedRABFill.Passed p := by
  refine and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_)
  rw [visits_iff,visits_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => run_iff

def Pass (strict : Bool) (effective : String) :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ IteratorFragments.Spells TypedRABFill.read true items source ∧
    TypedRABFill.grouped items = some p ∧ Passed p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABFill.Staged.Pass strict effective :=
  ⟨fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mp ok⟩,
    fun ⟨pre,src,items,p,h,c,lex,read,ok⟩ => ⟨pre,src,items,p,h,c,lex,read,passed_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedRABFill.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedRABFill.Staged.passBoth cert bind comment strict)

end JsProof.Test262.ResizeFill
