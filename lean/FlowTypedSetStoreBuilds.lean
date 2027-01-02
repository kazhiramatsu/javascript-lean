import FlowTypedSetStorePrefix
import FlowTypedCtorNewData

/-! A live factory allocation and replays for both byte orders form
one checkable row. The independent method-lookup contract ranges over
all possible capacities, including those outside the current trace. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStoreComposition
open TypedSetStore
open Objects.TypedArrays (Element Capacity Witness)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open ByteConversions (Column)
open Objects.DataViews (History)
open TypedColumnPlans (writes writes_iff)
variable {e : Element} {f : Factory} {le : Bool} {w : Witness} {xs : Column}
  {a : Edit} {es : Edits} {log prior : History}
open TypedArrayFactoryComposition (build build_iff actual followed)
open TypedStaticStore (record layout)
open TypedSetGateComposition (Linked)
open TypedCtorNewComposition (expect expect_iff)
open Flow.Linear (isolate isolate_iff)

def run (w : Witness) (le : Bool) (xs : Column) (es : Edits) : Code Unit Unit :=
  (isolate [] (replay w le xs es)).bind fun _ => .done ()

theorem run_iff : Trace (run w le xs es) () () () ↔
    ∃ log, Trace (replay w le xs es) [] () log := by
  rw [run,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,log⟩,⟨⟩,ok,_⟩
    exact ⟨log,Flow.VM.execution_iff.mpr (isolate_iff.mp ok).1⟩
  · rintro ⟨log,ok⟩
    exact ⟨((),log),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok,rfl⟩,.done⟩

def buildBoth (xs : Column) (es : Edits) (e : Element) (f : Factory) : Code Unit Unit :=
  let w := record xs.length e f
  (assertResult (build (.via xs.length) e f) (actual (.via xs.length) e f)).bind fun _ =>
    (expect (w.length = some xs.length)).bind fun _ =>
      (run w false xs es).bind fun _ => run w true xs es

theorem both_iff :
    (Trace (buildBoth xs es e f) () () () ∧ ∀ cap, Linked (layout xs.length e f) cap) ↔
      Concrete xs es e f := by
  rw [← built_iff,Built,buildBoth]
  dsimp only
  rw [followed,assert_iff,followed,expect_iff,followed,run_iff,run_iff]
  constructor
  · rintro ⟨⟨a,n,x,y⟩,m⟩
    exact ⟨a,m,n,fun le => by cases le with | false => exact x | true => exact y⟩
  · rintro ⟨a,m,n,r⟩; exact ⟨⟨a,n,r false,r true⟩,m⟩

end JsProof.Test262.TypedSetStoreComposition
