import FlowResizeCallbackTarget

/-! Validate and capture the length once, selecting map species
immediately. Filter instead constructs from the post-loop witness
after all callback effects and the final source capacity are known. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open TypedRABCallback (Creates Stored validated)
open TypedSpeciesDefault (expose)
open Flow.TypedValidation (enter enter_iff)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedArrayFactoryComposition (required followed)
variable {out : Trail TypedRABCallback.State}

def whenTrue (q : Prop) [Decidable q] (task : Code Unit Unit) : Code Unit Unit :=
  if q then task else .done ()

theorem when_iff {q : Prop} [Decidable q] {task : Code Unit Unit} :
    Trace (whenTrue q task) () () () ↔ (q → Trace task () () ()) := by
  rw [whenTrue]
  by_cases h : q
  · rw [ite_eq_left h]
    exact ⟨fun ok _ => ok,fun ok => ok h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ yes => False.elim (h yes),fun _ => .refl⟩

def setup (c : Case) (e : Element) (before : Block) (derived : Bool) : Code Unit Unit :=
  let w := c.view.region.record e before
  (assertResult (Flow.TypedValidation.enter (expose w) (fun _ => w.capacity) (.object w.id)) (.normal w)).bind fun _ =>
    require (w.length = some c.length) <|
    whenTrue (c.method = .map) (create w c.length derived)

theorem setup_iff :
    Trace (setup c e before derived) () () () ↔
      let w := c.view.region.record e before
      (w.length = some c.length ∧ validated w = .normal w) ∧
        (c.method = .map → Creates w c.length derived) := by
  rw [setup]
  dsimp only
  rw [followed,assert_iff,required,when_iff]
  exact ⟨fun ⟨brand,len,send⟩ => ⟨⟨len,enter_iff.mp brand⟩,fun map => create_iff.mp (send map)⟩,
    fun ⟨⟨len,brand⟩,make⟩ => ⟨enter_iff.mpr brand,len,fun map => create_iff.mpr (make map)⟩⟩

def finish (c : Case) (e : Element) (le : Bool) (before after : Block)
    (derived : Bool) (out : Trail TypedRABCallback.State) :=
  let w := c.view.region.record e (phase before after (TypedRABCallback.project out.heap))
  (whenTrue (c.method = .filter) (create w 0 derived)).bind fun _ =>
    (whenTrue (c.method = .map) (store e le c.length out.heap.extra.output.reverse)).bind fun _ =>
      checks c (format e).big out

theorem finish_iff :
    Trace (finish c e le before after derived out) () () () ↔
      (c.method = .filter → Creates (c.view.region.record e
        (phase before after (TypedRABCallback.project out.heap))) 0 derived) ∧
      (c.method = .map → Stored e le c.length out.heap.extra.output.reverse) ∧
      Trace (checks c (format e).big out) () () () := by
  rw [finish]
  dsimp only
  rw [followed,when_iff,followed,when_iff]
  exact ⟨fun ⟨f,m,o⟩ => ⟨fun h => create_iff.mp (f h),fun h => store_iff.mp (m h),o⟩,
    fun ⟨f,m,o⟩ => ⟨fun h => create_iff.mpr (f h),fun h => store_iff.mpr (m h),o⟩⟩

end JsProof.Test262.ResizeClosure
