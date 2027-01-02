import FlowResizeLengthRead
import FlowLinearObservations

/-! Preserve the getter result and its heap on each assertion.
Branch on the actual element width and carry a floored count from
the arithmetic operation into the whole remaining assertion list. -/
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
open Flow.Linear.Observations (Preserved preserved_iff)
open TypedRABLength (Executed Tests)

def Checks (s : Shape) (e : Element) (n : Nat) (saved : Option Nat) (xs : List Check) :=
  ∀ fn, Preserved (fun q => projection e .prototype q.getter.key)
    (fun q => check s e n s.offset saved q fn) xs

theorem checks_iff : Checks s e n saved xs ↔ Tests s e n s.offset saved xs := by
  induction xs with
  | nil => exact ⟨fun _ => .done,fun _ _ => preserved_iff.mpr fun _ h => nomatch h⟩
  | cons x xs ih =>
    constructor
    · intro ran
      exact .step (observed_iff.mp fun fn => preserved_iff.mp (ran fn) x (.head _))
        (ih.mp fun fn => preserved_iff.mpr fun q m =>
          preserved_iff.mp (ran fn) q (.tail _ m))
    · intro old fn
      cases old with
      | step first rest =>
        apply preserved_iff.mpr
        intro q hit
        cases hit with
        | head => exact observed_iff.mpr first fn
        | tail _ m => exact preserved_iff.mp (ih.mpr rest fn) q m

def measured (e : Element) (n offset : Nat) (off : Bool) : Code Unit Nat :=
  (subtract n offset off).bind (floor e.bytes)

theorem measured_iff :
    Trace (measured e n offset off) () k () ↔
      ∃ x, TypedRABLength.minus n offset off = some x ∧
        TypedRABLength.Divided e.bytes x true k := by
  rw [Trace,Flow.VM.execution_iff,measured,Runs.bind_iff]
  have sub : ∀ x, Runs machine (subtract n offset off) () x () ↔
      TypedRABLength.minus n offset off = some x := by
    intro x
    rw [Flow.Linear.runs_iff,subtract_eq]
    cases TypedRABLength.minus n offset off with
    | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
    | some _ => exact ⟨fun h => congrArg some (Prod.mk.inj (Option.some.inj h)).1,
        fun h => by cases h;rfl⟩
  exact ⟨fun ⟨x,⟨⟩,minus,div⟩ => ⟨x,(sub x).mp minus,floor_iff.mp (Flow.VM.execution_iff.mpr div)⟩,
    fun ⟨x,minus,div⟩ => ⟨x,(),(sub x).mpr minus,Flow.VM.execution_iff.mp (floor_iff.mpr div)⟩⟩

def Evaluated (s : Shape) (e : Element) (n : Nat) : Body → Prop
  | .simple tests => Checks s e n s.fixed tests
  | .branch width yes no => Checks s e n none (if e.bytes = width then yes else no)
  | .floored x subtractOffset tests => ∃ count,
      Trace (measured e x s.offset subtractOffset) () count () ∧ Checks s e n (some count) tests

theorem evaluated_iff : Evaluated s e n body ↔ Executed s e n body := by
  constructor
  · cases body with
    | simple => exact fun h => .simple (checks_iff.mp h)
    | branch => exact fun h => .branch (checks_iff.mp h)
    | floored =>
      rintro ⟨count,ran,checks⟩
      obtain ⟨x,cut,div⟩ := measured_iff.mp ran
      exact .floored cut div (checks_iff.mp checks)
  · intro h
    cases h with
    | simple checks => exact checks_iff.mpr checks
    | branch checks => exact checks_iff.mpr checks
    | floored cut div checks =>
      exact ⟨_,measured_iff.mpr ⟨_,cut,div⟩,checks_iff.mpr checks⟩

end JsProof.Test262.ResizeLength
