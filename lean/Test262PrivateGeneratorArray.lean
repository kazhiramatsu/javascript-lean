import Test262PrivateGeneratorLex
import ObjectArrayLiteralFrame

/-!
A forwarded argument is a fresh dense array literal. The model uses the
ordinary array descriptors for its length and cells. No inherited read
or observer of its other properties is admitted.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

open Objects.Arrays

def arrayFactory : Factory Memory := ⟨none,fun _ data => data⟩

def contents : List Datum → Contents
  | [] => .empty
  | x :: xs => .item (.primitive x) (contents xs)

/-- Structural lookup keeps the source certificate independent of
    default values for out-of-bounds access. -/
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: tail, i+1 => nth tail i

def cells : List Datum → Slots
  | [] => []
  | x :: xs => some (.primitive x) :: cells xs

theorem cell_count (items : List Datum) : (cells items).length = items.length := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem cells_literal (h : Store) (items : List Datum) :
    Accumulates arrayFactory h (contents items) (cells items) h := by
  induction items with
  | nil => exact .empty
  | cons _ _ ih => exact .item ih

theorem cell_at {items i v} (hit : nth (items : List Datum) i = some v) :
    i < items.length ∧ slot (cells items) i = some (.primitive v) := by
  induction items generalizing i with
  | nil => cases hit
  | cons x xs ih =>
    cases i with
    | zero => cases hit; exact ⟨Nat.zero_lt_succ _,rfl⟩
    | succ i =>
      have tail := ih (i := i) hit
      exact ⟨Nat.succ_lt_succ tail.1,tail.2⟩

def materialize (h : Store) (items : List Datum) :=
  arrayFactory.create h (contents items)

def Dense (h : Store) (arr : ObjectId) (items : List Datum) : Prop :=
  ∃ o, h.node arr = some o ∧ lengthOf o = some (items.length,true) ∧
    ∀ i v, nth items i = some v → o.own (Assign.indexKey i) = some (.fresh (.primitive v))

theorem materialized {h items arr next} (ok : materialize h items = some (arr,next)) :
    h.node arr = none ∧ next.extra = h.extra ∧ Dense next arr items ∧
      ∀ i obj, h.node i = some obj → next.node i = some obj := by
  have made := create_iff.mp ok
  refine ⟨made.fresh,?_,?_,fun _ _ keep => made.frame keep⟩
  · obtain ⟨rfl,xs,u,o,steps,_,rfl⟩ := made
    have same := Prod.mk.inj (Option.some.inj (steps.run.symm.trans (cells_literal _ items).run))
    cases same.2
    rfl
  · obtain ⟨rfl,xs,u,o,steps,literalOK,rfl⟩ := made
    have same := Prod.mk.inj (Option.some.inj (steps.run.symm.trans (cells_literal _ items).run))
    cases same.1
    cases same.2
    have length := (literal_length literalOK).1
    rw [cell_count] at length
    have small : items.length ≤ maxLength := by
      rw [Arrays.literal] at literalOK
      split at literalOK
      · rename_i bound; rw [cell_count] at bound; exact bound
      · cases literalOK
    refine ⟨o,Heap.node_setNode (arrayFactory.blank_node h) _,length,?_⟩
    intro i v hit
    obtain ⟨lt,cell⟩ := cell_at hit
    rw [literal_slot literalOK i (Nat.lt_of_lt_of_le lt small),cell]
    rfl

theorem Dense.read {h arr items i v} (dense : Dense h arr items)
    (hit : nth items i = some v) (call : Calls Memory) (fuel : Nat) :
    Get call h arr (Assign.indexKey i) (.object arr) (fuel+1) (.normal (.primitive v),h) := by
  obtain ⟨_,node,_,cell⟩ := dense
  exact ⟨_,.own node (cell i v hit),.data⟩

theorem Dense.frame {h arr items t} (dense : Dense h arr items)
    (same : ∀ i o, h.node i = some o → (t : Store).node i = some o) :
    Dense t arr items := by
  obtain ⟨o,node,props⟩ := dense
  exact ⟨o,same _ _ node,props⟩
end JsProof.Test262.Classes.PrivateGenerator
