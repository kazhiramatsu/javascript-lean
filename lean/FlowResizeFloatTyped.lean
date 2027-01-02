import FlowResizeFloatImage
import FlowResizeProbeCall
import Test262TypedRABFloat

/-! Reuse the same byte image for all typed searches. Dispatch precedes
each search, and neither read nor comparison modifies the image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open TypedRABFloat (input backing ResultAt Performed)
open IteratorResize (extent)
open TypedSetStoreComposition (assertResult assert_iff)

def assertionAt (p : IteratorFloat.Program) (e : Element) (le : Bool)
    (h : Bytes) (a : Assertion) :=
  assertResult (ResizeProbe.call e (backing p) (input p a e le h) (.done (.normal none)))
    (.normal (.primitive a.expected))

def Tested (p : IteratorFloat.Program) (e : Element) (le : Bool) (h : Bytes) (a : Assertion) :=
  ResizeProbe.Bound ⟨0,none⟩ e (extent e p.size h) a.method ∧
    TypedSearchComposition.Snapshots (backing p) (input p a e le h) () ∧
    Trace (assertionAt p e le h a) () () ()

theorem tested_iff : Tested p e le h a ↔ ResultAt p e le h a := by
  rw [Tested,assertionAt,assert_iff]
  exact ResizeProbe.observed_iff (p:=input p a e le h) (index:=.done (.normal none))
    (r:=⟨0,none⟩) rfl

def Results (p : IteratorFloat.Program) (e : Element) (le : Bool)
    (h : Bytes) (checks : List Assertion) :=
  Trace (Flow.Series.compile (assertionAt p e le h) checks) () () () ∧
    ∀ a ∈ checks, Tested p e le h a

theorem results_iff :
    Results p e le h checks ↔ Performed p e le h checks := by
  induction checks with
  | nil =>
    exact ⟨fun _ => .done,fun _ => ⟨Flow.VM.execution_iff.mpr .done,fun _ bad => nomatch bad⟩⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨ran,all⟩
      obtain ⟨⟨⟩,_,tail⟩ := Flow.Series.cons.mp (Flow.VM.execution_iff.mp ran)
      exact .step (tested_iff.mp (all a (.head _)))
        (ih.mp ⟨Flow.VM.execution_iff.mpr tail,fun x m => all x (.tail _ m)⟩)
    · intro old
      cases old with
      | step first tail =>
        have head := tested_iff.mpr first
        obtain ⟨trace,all⟩ := ih.mpr tail
        refine ⟨Flow.VM.execution_iff.mpr (Flow.Series.cons.mpr
          ⟨(),Flow.VM.execution_iff.mp head.2.2,Flow.VM.execution_iff.mp trace⟩),?_⟩
        intro x m
        cases m with
        | head => exact head
        | tail _ hit => exact all x hit

end JsProof.Test262.ResizeFloat
