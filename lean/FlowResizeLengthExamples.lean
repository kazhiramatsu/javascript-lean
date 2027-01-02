import FlowResizeLengthCreate
import FlowResizeLengthRead

/-! For fresh views, the buffer getter and the assertion refer to
the very layout just constructed. Only the prototype examples require
the legacy accessor, observed on both buffer modes. -/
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
open TypedRABLength (One All Prototype accessor heap parent)
open Objects.Prototypes (legacyKey)
open TypedStorage (Returned returned_iff)
variable {ex : Example} {cases : List Example} {size count : Nat}

def ExampleAt (n offset : Nat) (e : Element) (ex : Example) :=
  ∃ start, Trace (amount e.bytes offset none ex.start) () start () ∧
    let shape := Shape.mk start ex.count
    Built shape e n ∧ Returned (shape.layout e) (.live n) .buffer (.object bufferId) ∧
      Observed shape e n offset none ex.test

theorem example_iff : ExampleAt n offset e ex ↔ One n offset e ex :=
  ⟨fun ⟨start,position,built,buf,checked⟩ => ⟨start,amount_iff.mp position,
      built_iff.mp built,returned_iff.mp buf,observed_iff.mp checked⟩,
    fun ⟨start,position,built,buf,checked⟩ => ⟨start,amount_iff.mpr position,
      built_iff.mpr built,returned_iff.mpr buf,observed_iff.mpr checked⟩⟩

def Examples (n offset : Nat) (e : Element) : List Example → Prop
  | [] => True
  | x::xs => ExampleAt n offset e x ∧ Examples n offset e xs

theorem examples_iff : Examples n offset e cases ↔ All n offset e cases := by
  induction cases with
  | nil => exact ⟨fun _ => .done, fun _ => True.intro⟩
  | cons ex rest ih =>
    constructor
    · exact fun h => .cons (example_iff.mp h.1) (ih.mp h.2)
    · intro h
      cases h with
      | cons one all => exact ⟨example_iff.mpr one,ih.mpr all⟩

def Parents (e : Element) (n size count : Nat) :=
  let v := Shape.mk 0 (some count)
  Trace (build v e n false 0 2) () (.ok ⟨2,⟨e,0,0,some count⟩,.live n⟩) () ∧
  Trace (build v e size true 1 3) () (.ok ⟨3,⟨e,1,0,some count⟩,.live size⟩) () ∧
  ∀ derived, let h := heap derived
    TypedIntrinsic.Read accessor h 3 legacyKey 5 (.normal (.object (parent derived))) h ∧
    TypedIntrinsic.Read accessor h 2 legacyKey 5 (.normal (.object (parent derived))) h

theorem parents_iff : Parents e n size count ↔ Prototype e n size count := by
  unfold Parents Prototype
  exact and_congr build_iff (and_congr build_iff (forall_congr' fun _ =>
    and_congr TypedIntrinsic.trace_iff TypedIntrinsic.trace_iff))

end JsProof.Test262.ResizeLength
