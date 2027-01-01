import FlowTemporalDenseBag
import Test262TemporalBoundaryFragments

/-!
The three amount sources take distinct paths. An ordinary days bag is
allocated and read, a direct duration passes through unchanged, and
negation looks up a method on the duration before allocating its result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

abbrev Plan := TemporalDense.Program
open TemporalBoundary (dayBag num Bag Reversed Span Supplied)
variable {n : Int}

def bag (r : Host) (n : Int) (i : ObjectId) : Plan S :=
  capture fun w _ =>
    seq (push (dayBag r n) i) <|
      after (expect (TemporalWorld.checkAt 1 i (key "days") (num n)) ())
        fun t _ => t.heap.node i = some (dayBag r n) ∧ t.internal i = none ∧ w.extendsHeap t

theorem bag_iff : Pass (bag r n i) w a t b ↔ Bag r n w i t ∧ b = a := by
  rw [bag,capture_iff,seq_iff]
  constructor
  · rintro ⟨m,l,alloc,rest⟩
    obtain ⟨fresh,heap,rfl⟩ := push_iff.mp alloc
    obtain ⟨step,node,slot,kept⟩ := after_iff.mp rest
    obtain ⟨probe,same⟩ := expect_iff.mp step
    obtain ⟨seen,rfl⟩ := TemporalWorld.checkAt_iff.mp probe
    exact ⟨⟨fresh,heap,node,slot,seen,kept⟩,same⟩
  · rintro ⟨h,rfl⟩
    exact ⟨t,_,push_iff.mpr ⟨h.id,h.heap,rfl⟩,
      after_iff.mpr ⟨expect_iff.mpr ⟨TemporalWorld.checkAt_iff.mpr ⟨h.get,rfl⟩,rfl⟩,
        h.node,h.slot,h.kept⟩⟩

def negate (r : Host) (d : Amount) (i j : ObjectId) : Plan S :=
  before (fun w _ => Span r d w i) <|
    probe i (key "negated") (.object r.negate) <|
    before (fun w _ => ∀ cont : ObjectId → List V → Heap S → Option (Objects.Outcome S Unit),
      enter w.slots (.require .duration) (.object i) [] w.heap cont = cont i [] w.heap) <|
    after (duration r d.negated j) fun t _ => i ≠ j ∧ Span r d t i

theorem negate_iff : Pass (negate r d i j) w a t b ↔ Reversed r d i w j t ∧ b = a := by
  rw [negate,before_iff,probe_iff,before_iff,after_iff,duration_iff]
  exact ⟨fun ⟨input,read,gate,⟨made,eq⟩,fresh,kept⟩ =>
      ⟨⟨input,read,gate,made,fresh,kept⟩,eq⟩,
    fun ⟨h,eq⟩ => ⟨h.initial,h.lookup,h.enter,⟨h.result,eq⟩,h.fresh,h.preserved⟩⟩

def supply (r : Host) (i : ObjectId) : Source → Plan S
  | .literal sub forward => bag r (TemporalBoundary.one sub forward).days i
  | .span j d false => check fun w _ => i = j ∧ Span r d w j
  | .span j d true => negate r d j i

theorem supply_iff : Pass (supply r i src) w a t b ↔ Supplied r w src i t ∧ b = a := by
  cases src with
  | literal =>
    rw [supply,bag_iff]
    constructor
    · rintro ⟨h,eq⟩; exact ⟨.literal h,eq⟩
    · rintro ⟨h,eq⟩; cases h with | literal first => exact ⟨first,eq⟩
  | span j d reverse =>
    cases reverse with
    | false =>
      rw [supply,check_iff]
      constructor
      · rintro ⟨⟨rfl,span⟩,rfl,eq⟩; exact ⟨.direct span,eq⟩
      · rintro ⟨h,eq⟩; cases h with | direct span => exact ⟨⟨rfl,span⟩,rfl,eq⟩
    | true =>
      rw [supply,negate_iff]
      constructor
      · rintro ⟨h,eq⟩; exact ⟨.negate h,eq⟩
      · rintro ⟨h,eq⟩; cases h with | negate first => exact ⟨first,eq⟩

end JsProof.Test262.TemporalBoundaryComposition
