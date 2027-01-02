import FlowTypedRangeLookup
import FlowTypedRangeHooks
import FlowTypedTransferDirect
import Test262TypedRange

/-! Each actual factory encloses an ordered walk over constructor
kinds, then over independent input rows. The side conditions keep byte
representations and hooks universally quantified per visit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeComposition
open TypedRange
open Objects (Heap)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Ranges (Ops Request)
open TypedArrayFamily (Family Factory Features)
open TypedSetGate (isBig)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedRanges (Port Models Command prepare prepare_iff)
open GeneratorMeta (V str)
open Values (Datum)
open DataViewFlow (Trace)
open TypedArrayFamily (Visits)
open TypedArraySetup (factories)
open TypedTransferPlans (Direct direct_iff)
open TypedArrayStates (Layout)
variable {A : Type} {xs : List A} {good : A → Prop}

theorem sequence_iff : Sequence good xs ↔ ∀ x ∈ xs, good x :=
  TypedTransferPlans.each .done (fun _ _ =>
    ⟨fun ok => by cases ok with | next now rest => exact ⟨now,rest⟩,
      fun ⟨now,rest⟩ => .next now rest⟩) xs

def Across (k : Family) (fs : Features → List Factory)
    (step : Element → Factory → Code Unit Unit) (side : Element → Factory → Prop) :=
  ∀ flags half, Direct (fun f e => step e f) (fun f e => side e f) (k.elements half) (fs flags)

theorem across_iff {k : Family} {fs : Features → List Factory}
    {step : Element → Factory → Code Unit Unit} {side goal : Element → Factory → Prop}
    (one : ∀ e f, (Trace (step e f) () () () ∧ side e f) ↔ goal e f) :
    Across k fs step side ↔
      ∀ flags half, Sequence (fun f => Visits (goal · f) (k.elements half)) (fs flags) :=
  forall_congr' fun _ => forall_congr' fun _ =>
    (direct_iff (ok:=fun f e => goal e f) (fun f e => one e f)).trans sequence_iff.symm

def Rows (k : Family) (xs : List A)
    (step : Element → Factory → A → Code Unit Unit)
    (side : Element → Factory → A → Prop) :=
  Across k (factories .mutable)
    (fun e f => Flow.Series.compile (step e f) xs)
    (fun e f => ∀ x ∈ xs, side e f x)

theorem rows_iff {k : Family}
    {step : Element → Factory → A → Code Unit Unit}
    {side goal : Element → Factory → A → Prop}
    (one : ∀ e f x, (Trace (step e f x) () () () ∧ side e f x) ↔ goal e f x) :
    Rows k xs step side ↔ Roster k (fun e f => Sequence (goal e f) xs) := by
  apply across_iff
  intro e f
  rw [TypedArrayVisits.each,sequence_iff]
  exact ⟨fun ⟨run,req⟩ x m => (one e f x).mp ⟨run x m,req x m⟩,
    fun all => ⟨fun x m => ((one e f x).mpr (all x m)).1,
      fun x m => ((one e f x).mpr (all x m)).2⟩⟩

def property : Request → String
  | .copyWithin .. => "copyWithin"
  | .fill .. => "fill"

def entry : Request → TypedArrayBrands.Entry
  | .copyWithin .. => method
  | .fill .. => filler

def select (q : Request) (e : Element) := member (property q) (entry q) e
def Found (q : Request) := Linked (property q) (entry q)

theorem found_iff {q : Request} {l : Layout} {cap : Capacity} :
    (Trace (select q l.kind) () () () ∧ Found q l cap) ↔
      Lookup (property q) (entry q) l cap := member_iff

end JsProof.Test262.TypedRangeComposition
