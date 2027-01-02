import FlowTypedSpeciesEdit
import FlowTypedSpeciesCreate
import FlowTypedCallbackCountBody
import FlowTypedAnswerFile
import Test262TypedFilterOrder

/-! Species resolution may invoke either the constructor getter or the
species getter. A separate meter records its receiver, arguments and
the exact callback count visible at that time. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrderComposition
open TypedFilterOrder
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element Witness)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff)
open DataViewFlow (Trace)
open TypedCallbackCount (source)
variable {p : TypedFilterOrder.Program} {k : Element} {f : Factory} {le symbol : Bool}
  {mem : Objects.DataViews.Bytes} {fam : Family} {w : Witness} {i n : Nat}
open Flow (Runs)
open Flow.Linear (machine)

def fire (n : Nat) : Flow.OrdinaryAccess.Dispatcher Meter Empty Empty :=
  fun id receiver args => .read fun h =>
    if id = 4 then
      let count := h.extra.count
      .write {h with extra:=⟨count,same count n,some (receiver,args,count)⟩} (.done (.normal .undef))
    else .done .typeError

theorem dispatch (n : Nat) : Flow.OrdinaryAccess.Dispatches machine (fire n) (getter n) := by
  intro id receiver args h ans t
  rw [Flow.Linear.runs_iff,fire,effect]
  dsimp only [getter]
  split <;> rfl

def builder : Flow.TypedSpecies.Builder Meter Empty Empty := fun id args =>
  require (id = 2 ∧ args = .size 0) (.done (.normal (.object TypedSpecies.resultId)))

theorem builds (n : Nat) (k : Element) :
    Flow.TypedSpecies.ImplementsBuilder machine (allocate n k) builder := by
  intro id args s ans t
  rw [builder,require_iff,Runs.done_iff]
  change _ ↔ (if id = 2 ∧ args = Objects.TypedArrays.Species.Arguments.size 0
    then some (Objects.Completion.normal (.object TypedSpecies.resultId),s) else none) = some (ans,t)
  by_cases hit : id = 2 ∧ args = .size 0
  · rw [ite_eq_left hit,Option.some.injEq,Prod.mk.injEq]
    exact ⟨And.right,fun pair => ⟨hit,pair⟩⟩
  · rw [ite_eq_right hit]
    exact ⟨fun h => False.elim (hit h.1),fun h => (by cases h)⟩

def Metered (symbol : Bool) (i n : Nat) (w : Witness) :=
  Trace (Flow.TypedSpecies.produce (allocate n w.view.element) (fire n) builder w (.size 0))
    (entered symbol i) (.normal (fresh w.view.element 0)) (returned symbol i n)

theorem metered_iff : Metered symbol i n w ↔
    Objects.TypedArrays.Species.Produced (allocate n w.view.element) w (.size 0)
      (entered symbol i) (.normal (fresh w.view.element 0),returned symbol i n) :=
  Flow.TypedSpecies.produced (ops:=allocate n w.view.element) (dispatch n) (builds n _)

theorem earlier (small : n ≤ 2^53) (early : i < n) (symbol : Bool) (w : Witness) :
    Metered symbol i n (original w) ∧ (returned symbol i n).extra.before = false :=
  ⟨metered_iff.mpr (produced symbol i n w),premature symbol early small⟩

end JsProof.Test262.TypedFilterOrderComposition
