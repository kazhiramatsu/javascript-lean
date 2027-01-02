import FlowTypedCopyOffsetObserve
import FlowTypedCopyOffsetLookup
import FlowTypedRangeHooks
import FlowTypedSetTablesEntry

/-! Lookup and conversion select a single plan, which both views use
for all subsequent accesses in that byte order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : TypedCopyOffset.Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open TypedRangeComposition (normal normal_iff)
open TypedRange (start)
open TypedCtorNewComposition (executeAt executeAt_iff)
open TypedArrayFamily (projection)

def Executed (p : TypedCopyOffset.Program) (f : Factory) (e : Element) :=
  Created p.input.length e f ∧ Resolved p.input.length e f ∧
  ∀ le, ∃ h c last t,
    TypedSetTablesComposition.Created .factory p.input e f le h ∧
    Trace (normal .numeric (aliasView p e f).length p.request) start
      (.normal (.copyWithin c (size p))) last ∧
    Observed p e f le h t c

theorem executed_iff : Executed p f e ↔ TypedCopyOffset.Executed p f e := by
  constructor
  · rintro ⟨init,lookup,run⟩
    refine ⟨created_iff.mp init,resolved_iff.mp lookup,fun le => ?_⟩
    obtain ⟨h,c,last,t,build,plan,after⟩ := run le
    obtain ⟨rfl,both⟩ := observed_iff.mp after
    exact ⟨h,c,last,TypedSetTablesComposition.created_iff.mp build,normal_iff.mp plan,both⟩
  · rintro ⟨init,lookup,run⟩
    refine ⟨created_iff.mpr init,resolved_iff.mpr lookup,fun le => ?_⟩
    obtain ⟨h,c,last,build,plan,both⟩ := run le
    exact ⟨h,c,last,_,TypedSetTablesComposition.created_iff.mpr build,normal_iff.mpr plan,
      observed_iff.mpr ⟨rfl,both⟩⟩

def select (fn : Objects.Calls Unit) (_ : Factory) (e : Element) : Code Unit Unit :=
  let proto := projection e .prototype (.named "copyWithin")
  executeAt (read e fn) proto (.normal (.object TypedRange.method.id)) proto

theorem selected_iff :
    (Executed p f e ∧ ∀ fn, Trace (select fn f e) () () ()) ↔
      TypedCopyOffset.Executed p f e := by
  refine ⟨fun ok => executed_iff.mp ok.1,fun ok => ?_⟩
  have checked := executed_iff.mpr ok
  exact ⟨checked,fun fn => executeAt_iff.mpr (checked.2.1.2.2.2.1 fn)⟩

end JsProof.Test262.TypedCopyOffsetComposition
