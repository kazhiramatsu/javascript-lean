import ObjectIntlDateKindRange
import ObjectTemporalPayload

/-!
A representative object ID for each fresh argument. This projection preserves the initialized family and all other Temporal slot tests. It does not identify two same-kind objects in the general range algorithm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateKind
open Temporal (Family World)

def index : Family → ObjectId
  | .instant => 18
  | .date => 19
  | .dateTime => 20
  | .monthDay => 21
  | .time => 22
  | .yearMonth => 23
  | .zonedDateTime => 24
  | .duration => 25

def receiver (f : Family) := Value.object (index f)
def marks : Temporal.Slots := fun i f => decide (f ≠ .duration) && decide (i = index f)

theorem index_unique {a b} (same : index a = index b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases same

theorem same_mark {a} (eligible : a ≠ .duration) (b : Family) :
    marks (index a) b = decide (a = b) := by
  by_cases eq : a = b
  · cases eq;rw [marks,decide_eq_true eligible,Bool.true_and,decide_eq_true rfl,decide_eq_true rfl]
  · rw [marks,decide_eq_false eq,decide_eq_false (fun same => eq (index_unique same)),Bool.and_false]

theorem preserves {S : Type} {world next : World S} {p : Temporal.Payload}
    {i : ObjectId} {proto : Family → ObjectId}
    (allocated : world.Created proto p i next)
    (eligible : p.family ≠ .duration) (b : Family) :
    next.slots i b = marks (index p.family) b := by
  rw [same_mark eligible]
  by_cases eq : p.family = b
  · rw [decide_eq_true eq,← eq]
    exact allocated.2.2.2.2.1
  rw [decide_eq_false eq]
  exact allocated.2.2.2.2.2.1 b (Ne.symm eq)

theorem ready {a} (ok : a ≠ .duration) : supported marks (receiver a) = true :=
  identified (f:=a) ok ((same_mark ok a).trans (decide_eq_true rfl))

theorem mismatch {a b} (left : a ≠ .duration) (right : b ≠ .duration) (ne : a ≠ b) :
    conflict marks (receiver a) (receiver b) = true :=
  distinct left ((same_mark left a).trans (decide_eq_true rfl))
    ((same_mark right a).trans (decide_eq_false (Ne.symm ne)))

theorem mixed (a b) (left : a ≠ .duration) (right : b ≠ .duration) :
    conflict marks (receiver a) (receiver b) = decide (a ≠ b) := by
  by_cases e : a = b
  · cases e
    cases a <;> rfl
  exact (mismatch left right e).trans (decide_eq_true e).symm

end JsProof.Objects.Intl.DateKind
