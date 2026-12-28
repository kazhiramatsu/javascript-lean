import ObjectIteratorIndexed

/-!
ECMA-262 (2026) §23.1.5.2.1 reads the index before requesting
the length and writes index + 1 before reading the element.
A normal advance with pure reads has the same public observations
as the suspended generator of ECMA-262 (2025) §23.1.5.1.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}


def finish (p : Layout) (w : World S) := emit p w .undef true

def perform (ops : Ops S) (a n : Nat) (k : Kind) (len : Nat) (t : World S) : Option (Answer S) :=
  if len ≤ ArraySearch.limit then
    if n < len then do
      let (v,u) ← select ops a n (advance t n) k
      return emit ops.proto u v false
    else some (finish ops.proto (stopped t))
  else none

def next (ops : Ops S) (w : World S) : Option (Answer S) :=
  match w.cursor.source with
  | none => some (finish ops.proto w)
  | some a => do
    let (len,t) ← ops.length w a
    perform ops a w.cursor.index w.cursor.kind len t

inductive Step (ops : Ops S) (w : World S) : Answer S → Prop where
  | completed (endState : w.cursor.source = none) :
      Step ops w (finish ops.proto w)
  | exhausted (openState : w.cursor.source = some a)
      (measured : ops.length w a = some (len,u)) (bound : len ≤ ArraySearch.limit)
      (over : len ≤ w.cursor.index) : Step ops w (finish ops.proto (stopped u))
  | emit (openState : w.cursor.source = some a)
      (measured : ops.length w a = some (len,u)) (bound : len ≤ ArraySearch.limit)
      (before : w.cursor.index < len)
      (picked : Selected ops a w.cursor.index (advance u w.cursor.index) w.cursor.kind (v,t)) :
      Step ops w (Indexed.emit ops.proto t v false)

variable {ops : Ops S} {w : World S} {out : Answer S}

theorem step_iff : next ops w = some out ↔ Step ops w out := by
  constructor
  · intro ok
    unfold next at ok
    cases live : w.cursor.source <;> rw [live] at ok
    case none => cases ok;exact .completed live
    case some a =>
      obtain ⟨⟨len,u⟩,measured,last⟩ := Assign.bind_some_iff.mp ok
      change perform ops a w.cursor.index w.cursor.kind len u = some out at last
      unfold perform at last
      split at last
      next bound =>
        split at last
        next before =>
          obtain ⟨⟨_,_⟩,picked,eq⟩ := Assign.bind_some_iff.mp last
          cases eq
          exact .emit live measured bound before (select_iff.mp picked)
        next over =>
          cases last
          exact .exhausted live measured bound (Nat.le_of_not_gt over)
      · cases last
  · intro ran
    cases ran with
    | completed done => rw [next,done]
    | exhausted live measured bound over =>
      rw [next,live]
      exact Assign.bind_some_iff.mpr ⟨_,measured,by
        dsimp only
        rw [perform,ite_eq_left bound,ite_eq_right (Nat.not_lt.mpr over)]⟩
    | emit live measured bound before picked =>
      rw [next,live]
      exact Assign.bind_some_iff.mpr ⟨_,measured,by
        dsimp only
        rw [perform,ite_eq_left bound,ite_eq_left before]
        exact Assign.bind_some_iff.mpr ⟨_,select_iff.mpr picked,rfl⟩⟩

theorem Step.unique {other} (a : Step ops w out) (b : Step ops w other) : out = other :=
  Option.some.inj ((step_iff.mpr a).symm.trans (step_iff.mpr b))

theorem ended {a len u} (ran : Step ops w out) (live : w.cursor.source = some a)
    (measured : ops.length w a = some (len,u)) (over : len ≤ w.cursor.index) :
    out.2.cursor.source = none ∧
      IteratorResult.Created u.heap ops.proto.object .undef true out.1 out.2.heap := by
  cases ran with
  | completed closed => cases closed.symm.trans live
  | exhausted src size =>
    cases src.symm.trans live
    cases size.symm.trans measured
    exact ⟨rfl,IteratorResult.created _ _ _ _⟩
  | emit src size _ before =>
    cases src.symm.trans live
    cases size.symm.trans measured
    exact False.elim (Nat.not_lt.mpr over before)

theorem cannot_restart (done : w.cursor.source = none) (replacement : Heap S)
    (newOps : Ops S) :
    let later := {w with heap := replacement}
    next newOps later = some (finish newOps.proto later) ∧
      (finish newOps.proto later).2.cursor.source = none ∧
      IteratorResult.Created replacement newOps.proto.object .undef true
        (finish newOps.proto later).1 (finish newOps.proto later).2.heap :=
  ⟨step_iff.mpr (.completed done),done,IteratorResult.created _ _ _ _⟩

theorem after_exhaustion {a len u} (ran : Step ops w out) (live : w.cursor.source = some a)
    (measured : ops.length w a = some (len,u)) (over : len ≤ w.cursor.index)
    (newOps : Ops S) (replacement : Heap S) :
    let later := {out.2 with heap := replacement}
    next newOps later = some (finish newOps.proto later) :=
  (cannot_restart (ended ran live measured over).1 replacement newOps).1

theorem key_effect {a len u} (k : w.cursor.kind = .key) (live : w.cursor.source = some a)
    (measured : ops.length w a = some (len,u)) (before : w.cursor.index < len)
    (bound : len ≤ ArraySearch.limit) :
    Step ops w (emit ops.proto (advance u w.cursor.index) (number w.cursor.index) false) := by
  apply Step.emit live measured bound before
  rw [k]
  exact .key

theorem selected_index {a len u} (ran : Step ops w out) (k : w.cursor.kind = .key)
    (live : w.cursor.source = some a) (measured : ops.length w a = some (len,u))
    (before : w.cursor.index < len) :
    out.2.cursor.index = w.cursor.index + 1 ∧
      IteratorResult.Created u.heap ops.proto.object (number w.cursor.index) false out.1 out.2.heap := by
  have bound : len ≤ ArraySearch.limit := by
    cases ran with
    | completed closed => cases closed.symm.trans live
    | exhausted src size bound | emit src size bound =>
      cases src.symm.trans live
      cases size.symm.trans measured
      exact bound
  cases ran.unique (key_effect k live measured before bound)
  exact ⟨rfl,IteratorResult.created _ _ _ _⟩

end Indexed

end JsProof.Objects.Iteration
