import FlowTypedGetterView
import FlowTypedResizeMemory
import FlowTypedResizeView
import FlowTypedSetStoreHistory
import Test262TypedViewPlan

/-! Open named views in source order against the very same zeroed
block. The layout check forbids earlier names shadowing later ones. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewComposition
open TypedViewPlan
open IteratorResize (Region Site Buffer)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {l : Layout} {b c : Block} {s : Buffer}
  {x : Slot} {r : Region} {i v n : Nat}
open TypedResizeComposition (openView open_iff snapshot snapshot_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open TypedGetterComposition (Metadata width_iff)
open TypedGetter (Exact)

theorem found (ok : valid l = true) {site : Site} (mem : site ∈ l) :
    locate l site.name = some site.region := by
  induction l with
  | nil => cases mem
  | cons head rest ih =>
    obtain ⟨front,tail⟩ := Bool.and_eq_true_iff.mp ok
    rw [locate]
    cases mem with
    | head => rw [ite_eq_left rfl]
    | tail _ here =>
      have known := ih tail here
      have diff : site.name ≠ head.name := by
        intro same
        have unique := (Bool.and_eq_true_iff.mp front).2
        rw [← same,known] at unique
        cases unique
      exact (ite_eq_right diff).trans known

def sites (e : Element) (site : Site) :=
  assertResult (openView site.name.index (site.region.view e) (first e))
    (witness site.name site.region e (first e))

def beginViews (l : Layout) (e : Element) (le : Bool) :=
  (snapshot e le zero (first e)).bind fun _ => Flow.Series.compile (sites e) l

def Ready (l : Layout) (e : Element) (le : Bool) : Prop :=
  Metadata e "BYTES_PER_ELEMENT" (TypedArrayBrands.number e.bytes) ∧
  Exact (4*e.bytes) ∧ Exact (8*e.bytes) ∧ valid l = true ∧
  Trace (beginViews l e le) () () () ∧
  ∀ x r, locate l x = some r →
    Exact (r.offset*e.bytes) ∧ (∀ n, r.count = some n → Exact n) ∧
      Trace (openView x.index (r.view e) (first e)) () (witness x r e (first e)) ()

theorem ready_iff : Ready l e le ↔ Opened l e le := by
  rw [Ready,width_iff,beginViews,TypedArrayFactoryComposition.followed,snapshot_iff,
    TypedArrayVisits.each]
  constructor
  · rintro ⟨unit,size,cap,valid,⟨blank,_⟩,all⟩
    refine ⟨unit,size,cap,blank,valid,?_⟩
    intro x r loc
    obtain ⟨offset,count,open_⟩ := all x r loc
    exact ⟨offset,count,Objects.Resizable.create_iff.mp (open_iff.mp open_)⟩
  · intro ok
    refine ⟨ok.unit,ok.initial,ok.capacity,ok.unique,⟨ok.blank,?_⟩,?_⟩
    · intro site mem
      exact assert_iff.mpr <| open_iff.mpr <| Objects.Resizable.create_iff.mpr
        (ok.created (found ok.unique mem)).2.2
    · intro x r loc
      obtain ⟨offset,count,created⟩ := ok.created loc
      exact ⟨offset,count,open_iff.mpr (Objects.Resizable.create_iff.mpr created)⟩

end JsProof.Test262.TypedViewComposition
