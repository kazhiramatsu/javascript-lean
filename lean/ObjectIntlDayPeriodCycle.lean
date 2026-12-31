import ObjectIntlDayPeriodFind
import ValueDomain

/-!
Indexed operational trace of the transition-counting loop. The
comparison uses arrayAt with a negative relative index at midnight
and on the first expected label, including when the actual day starts
in the middle of a night. Track the counter by the jump list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open Values (Text)
open ArrayJoin (item)

inductive Loop (xs : List Text) : Nat → List Text → List (Text × Text) → Prop where
  | done : Loop xs i [] []
  | same : item xs i = some x → before xs i = some x →
      Loop xs (i+1) rest acc → Loop xs i (x::rest) acc
  | jump : item xs i = some x → before xs i = some prev → x ≠ prev →
      Loop xs (i+1) rest acc → Loop xs i (x::rest) ((prev,x)::acc)

theorem walk {xs rest : List Text} {i prev}
    (tail : ∀ k, item xs (i+k) = item rest k) (start : before xs i = some prev) :
    Loop xs i rest (changes prev rest) := by
  induction rest generalizing i prev with
  | nil => exact .done
  | cons x rest ih =>
    have h : item xs i = some x := tail 0
    have next := ih (i:=i+1) (prev:=x) (by
      intro k
      rw [Nat.add_assoc,Nat.add_comm 1 k]
      exact tail (k+1)) ((successor xs i).trans h)
    rw [changes]
    split
    next same => exact .same h (by rw [same,start]) next
    next diff => exact .jump h start diff next

def follows (labels : List Text) (e : Text × Text) :=
  match locate e.2 labels with
  | none => false
  | some idx => decide (before labels idx = some e.1)

theorem checkedEdge {labels e} (ok : follows labels e = true) :
    ∃ i, locate e.2 labels = some i ∧ before labels i = some e.1 ∧
    item labels i = some e.2 ∧ ∀ j, j < i → item labels j ≠ some e.2 := by
  unfold follows at ok
  split at ok
  · cases ok
  next i hit => exact ⟨i,hit,of_decide_eq_true ok,found hit⟩

theorem ordered (w : Width) : (edges w).all (follows (names w)) = true := by
  cases w <;> kernel_rfl

structure Chronology (labels xs : List Text) (jumps : List (Text × Text)) : Prop where
  unexpected : missing labels xs = []
  unused : missing xs labels = []
  trace : Loop xs 0 xs jumps
  predecessors : ∀ e ∈ jumps, ∃ i, locate e.2 labels = some i ∧
    before labels i = some e.1 ∧ item labels i = some e.2 ∧
    ∀ j, j < i → item labels j ≠ some e.2
  contiguous : jumps.length = labels.length

theorem chronological (w r) : Chronology (names w) (timeline w r) (edges w) := by
  obtain ⟨a,b⟩ := recognized w r
  refine ⟨a,b,?_,fun e mem => checkedEdge
    ((Values.checked_all _ _).mp (ordered w) e mem),rfl⟩
  rw [← transitions w r]
  exact walk (fun k => by rw [Nat.zero_add]) (midnight w r)

end JsProof.Objects.Intl.DayPeriod
