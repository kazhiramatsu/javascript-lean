import FlowTypedDefineSeriesSequence
import Test262TypedDefineSeries

/-! Certificate binding retains the exact chunked source. The observer
has its own identity and opens over the same first block as the named
views. All byte orders, element types and call hooks are covered. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefineSeriesComposition
open TypedViewPlan TypedViewComposition TypedDefineSeries
open IteratorResize (Buffer Region Image)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {le : Bool} {b c : Block} {i v n : Nat} {s t : Buffer}
  {ctx : Context} {p : TypedDefineSeries.Program} {x : Slot} {r : Region}
open IteratorFragments
open TypedResizeComposition (openView open_iff)

def Checked (p : TypedDefineSeries.Program) :=
  ∀ (e : Element) (le : Bool), Ready p.context.layout e le ∧
    Trace (openView 4 (full.view e) (first e)) () (observer e le (first e)).record () ∧
    ∀ hooks, Executed p.context e le hooks (zero,first e) p.commands

theorem checked_iff : Checked p ↔ Verified p := by
  constructor
  · intro ok e le
    obtain ⟨start,seen,run⟩ := ok e le
    exact ⟨ready_iff.mp start,Objects.Resizable.create_iff.mp (open_iff.mp seen),
      steps_iff.mp (run ⟨fun _ _ _ h => (.typeError,h),fun _ _ => false⟩)⟩
  · intro old e le
    obtain ⟨start,seen,steps⟩ := old e le
    exact ⟨ready_iff.mpr start,open_iff.mpr (Objects.Resizable.create_iff.mpr seen),
      fun _ => steps_iff.mpr steps⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body items p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Spells readPiece true items body ∧
    grouped items = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedDefineSeries.Pass strict effective :=
  ⟨fun ⟨h,b,ts,p,l,c,s,r,x⟩ => ⟨h,b,ts,p,l,c,s,r,checked_iff.mp x⟩,
    fun ⟨h,b,ts,p,l,c,s,r,x⟩ => ⟨h,b,ts,p,l,c,s,r,checked_iff.mpr x⟩⟩

theorem pass {src header body : String} (cert : TypedDefineSeries.Certificate body)
    (joined : src = header ++ body) (comment : headerOK header = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedDefineSeries.pass cert joined comment strict)

end JsProof.Test262.TypedDefineSeriesComposition
