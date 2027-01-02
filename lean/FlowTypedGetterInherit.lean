import FlowTypedGetterDescriptor

/-! Give a new object an actual typed array as its prototype. This
changes a prototype edge, without adding slots to the new object. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open Objects.Prototypes.Change (run update finish applied)

def relink : Code (Objects.Heap Store) (Objects.Completion Objects.Value) :=
  .read fun s =>
    fetch (update 0 s firstId (some targetId)) fun res =>
      let out := finish .object firstId res
      .write out.2 (.done out.1)

theorem relink_effect (s : Objects.Heap Store) :
    effect relink s = run 0 .object s (.object firstId) target := by
  rw [relink,effect,Flow.Linear.lookup]
  change _ = (update 0 s firstId (some targetId)).map _
  cases update 0 s firstId (some targetId) <;> rfl

def Edge (l : Layout) (n : Nat) :=
  let s := l.store (.live n)
  Selected .buffer ∧ s.slots targetId = some l.view ∧
  Trace relink (prior s) (.normal (.object firstId)) (later s) ∧
  (later s).node firstId = some {prototype:=some targetId} ∧
  Denied .buffer (later s).extra firstId

theorem edge_iff {l : Layout} : Edge l n ↔ Inherits l n := by
  constructor
  · rintro ⟨select,parent,step,linked,fail⟩
    rw [Trace,Flow.Linear.trace_iff,relink_effect] at step
    exact ⟨selected_iff.mp select,parent,applied step,linked,denied_iff.mp fail⟩
  · intro ok
    -- The fixed three-link prefix computes the update independently
    -- of the auxiliary slot store.
    exact ⟨selected_iff.mpr ok.selected,ok.parent,Flow.Linear.trace_iff.mpr rfl,
      ok.linked,denied_iff.mpr ok.rejected⟩

end JsProof.Test262.TypedGetterComposition
