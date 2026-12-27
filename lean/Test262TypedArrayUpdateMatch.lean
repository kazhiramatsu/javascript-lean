import Test262TypedArrayUpdateImage

/-! Establish the simulation from any prepared factory and from
a freshly detached version of a matching view. The ordinary heap is
arbitrary. A successful indexed query does not run a getter. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayUpdate
open Objects TypedArrays
open TypedArrayFamily (Family)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (atIndex)

def image (x : Sample) : Image :=
  ⟨x.family,if x.detached then none else some x.cells.length,
    fun j => .primitive ((atIndex x.cells j).getD .undef)⟩

theorem agrees {family : Family} {k : Element} (simple : family ≠ .all)
    (ok : family.contains k = true) : decide (family = .big) = TypedArrayWrite.isBig k := by
  cases family with
  | all => exact False.elim (simple rfl)
  | numeric | big => cases k <;> first | rfl | cases ok

theorem prepared {x : Sample} (ready : Prepared x k f little mem)
    (simple : x.family ≠ .all) (kind : x.family.contains k = true)
    (h : Heap S) :
    Mirrors (image x) (fromView (x.snapshot k f little mem)) (fromHeap (x.snapshot k f little mem) h) := by
  have shape : (x.snapshot k f little mem).record.view.element = k := by
    rw [Sample.snapshot];cases x.detached <;> rfl
  refine ⟨?_,?_,?_,?_⟩
  · change x.family.contains (x.snapshot k f little mem).record.view.element = true
    rw [shape];exact kind
  · change decide (x.family = .big) =
      TypedArrayWrite.isBig (x.snapshot k f little mem).record.view.element
    rw [shape];exact agrees simple kind
  · change (x.snapshot k f little mem).record.length = (image x).size
    rw [Sample.snapshot,image];cases x.detached with
    | true => rfl
    | false => exact ready.length
  · intro count size j short
    change (if x.detached then none else some x.cells.length) = some count at size
    cases status : x.detached with
    | true => rw [status] at size;cases size
    | false =>
      rw [status] at size;cases size
      obtain ⟨v,hit⟩ := TypedArrayIndex.in_range.mpr short
      change Objects.Value.primitive ((atIndex x.cells j).getD .undef) =
        (x.snapshot k f little mem).value j
      rw [ready.liveValue status j hit,hit];rfl

def Image.detach (a : Image) : Image := {a with size := none}

theorem Mirrors.detached {a : Image} {c : Layout} {s : State S} (ok : Mirrors a c s) :
    Mirrors a.detach c {s with capacity := .detached} :=
  ⟨ok.family,ok.agrees,rfl,(fun _ absent => by cases absent)⟩

end JsProof.Test262.TypedArrayUpdate
