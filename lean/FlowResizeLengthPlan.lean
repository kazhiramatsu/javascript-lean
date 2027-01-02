import FlowResizeLengthExamples
import FlowResizeLengthCycle

/-! Reuse the scan for fixed and auto-tracking layouts, including
intermediate out-of-bounds states. All width and prototype branches
use exactly the helper roster of the original profile. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Shape View Check Body Amount Round Example)
open Objects.TypedArrays (Element)
open TypedArrayBrands (number)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (projection Visits visits_iff)
open Flow.Linear (Code machine effect require require_iff fetch ask ask_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {s : Shape} {v : View} {n w k offset maximum : Nat}
  {saved : Option Nat} {a : Amount} {off enabled : Bool} {body : Body}
  {q : Check} {xs : List Check} {rs : List Round}
open ForOf.Resize (constructors)
open Objects.DataViews (zeros)
open TypedRABLength (Cycle Plan Run)
open TypedGetterComposition (Metadata width_iff)
variable {p : Plan}

theorem visit_congr {kinds : List Element} {left right : Element → Prop}
    (law : ∀ e, left e ↔ right e) : Visits left kinds ↔ Visits right kinds :=
  ⟨fun ok => visits_iff.mpr fun e m => (law e).mp (visits_iff.mp ok e m),
    fun ok => visits_iff.mpr fun e m => (law e).mpr (visits_iff.mp ok e m)⟩

def Watched (v : View) (n maximum : Nat) (first : Body) (rows : List Round) :=
  let b : Objects.Resizable.Block := ⟨n,maximum,zeros⟩
  ∀ enabled, Visits (Started v n) (constructors enabled) ∧ Sampled v enabled n first ∧
    ∃ t, Rounds v enabled b rows t ∧ Trace (Flow.Series.compile (step v enabled) rows) b () t

theorem watched_iff : Watched v n maximum body rs ↔ Cycle v n maximum body rs := by
  constructor
  · intro ok enabled
    obtain ⟨allocated,ran,t,seen,_⟩ := ok enabled
    exact ⟨(visit_congr fun _ => started_iff).mp allocated,sampled_iff.mp ran,
      rounds_iff.mp ⟨t,seen⟩⟩
  · intro ok enabled
    obtain ⟨allocated,ran,rounds⟩ := ok enabled
    obtain ⟨t,seen⟩ := rounds_iff.mpr rounds
    exact ⟨(visit_congr fun _ => started_iff).mpr allocated,sampled_iff.mpr ran,t,seen,trace seen⟩

def Apply (n maximum : Nat) : Plan → Prop
  | .fixed start span first rows => Watched ⟨start,some span⟩ n maximum first rows
  | .tracking start first rows => Watched ⟨start,none⟩ n maximum first rows
  | .views early offset late => ∀ enabled,
    Visits (fun e => Metadata e "BYTES_PER_ELEMENT" (number e.bytes) ∧
      Examples n 0 e early ∧ Examples n offset e late) (constructors enabled)
  | .prototypes size count => ∀ enabled,
    Visits (fun e => Parents e n size count) (constructors enabled)

theorem apply_iff : Apply n maximum p ↔ Run n maximum p := by
  cases p with
  | fixed | tracking => exact watched_iff
  | views =>
    exact forall_congr' fun _ => visit_congr fun _ =>
      and_congr width_iff (and_congr examples_iff examples_iff)
  | prototypes => exact forall_congr' fun _ => visit_congr fun _ => parents_iff

end JsProof.Test262.ResizeLength
