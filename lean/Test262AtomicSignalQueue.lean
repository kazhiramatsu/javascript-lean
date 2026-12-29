import Test262AtomicSignalMemory

/-!
The first call selects the sole blocking waiter exactly if registration happened already and there has been no intervening timeout. A second notification sees the empty queue. The wake is never retained as credit for a future registration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)

open AtomicNotify (State notify)

def enroll (agent k : Nat) (s : State S) : State S :=
  { s with waiting := fun j =>
    if j = k then s.waiting j ++ [.blocking agent] else s.waiting j }

def enter (p : Position) (a k : Nat) (s : State S) :=
  if p = .afterNotify then s else enroll a k s

def count (p : Position) := if p = .afterNotify then 0 else 1

def wakes (p : Position) (a : Nat) : List Effect :=
  if p = .afterNotify then [] else [.wake a]

def first (p : Position) (a k : Nat) (c : Limit) (s : State S) :=
  notify 0 k c.count (enter p a k s)

structure Pulse (p : Position) (a k : Nat) (c : Limit) (s : State S)
    (n : Nat) (t : State S) : Prop where
  step : first p a k c s = (n,t)
  result : n = count p
  after : t.waiting k = []
  sent : t.events = s.events ++ wakes p a
  other : ∀ j, j ≠ k → t.waiting j = s.waiting j
  state : t.extra = s.extra

theorem atCut (p : Position) (a k : Nat) (c : Limit) (s : State S)
    (clear : s.waiting k = []) :
    Pulse p a k c s (count p) (first p a k c s).2 := by
  have shape : (enter p a k s).waiting k =
      if p = .afterNotify then [] else [.blocking a] := by
    unfold enter
    split
    · exact clear
    · simp [enroll,clear]
  have choose : AtomicNotify.select c.count ((enter p a k s).waiting k) =
      ⟨if p = .afterNotify then [] else [.blocking a],[]⟩ := by
    rw [shape]
    cases c <;> cases p <;> rfl
  refine ⟨?_,rfl,?_,?_,?_,?_⟩
  · exact Prod.ext (by
      unfold first notify
      rw [choose]
      cases p <;> rfl) rfl
  · unfold first notify
    rw [choose]
    exact ite_eq_left rfl
  · unfold first notify
    rw [choose]
    cases p <;> rfl
  · intro j ne
    simp only [first,notify,ite_eq_right ne]
    unfold enter
    split
    · rfl
    · exact ite_eq_right ne
  · cases p <;> rfl

theorem Pulse.unique (left : Pulse p a k c s n t) (right : Pulse p a k c s m u) :
    n = m ∧ t = u := Prod.mk.inj (left.step.symm.trans right.step)

theorem Pulse.once (pulse : Pulse p a k c s n t) (later : Count) :
    (notify 0 k later t).1 = 0 ∧ (notify 0 k later t).2.waiting k = [] ∧
    (notify 0 k later t).2.events = s.events ++ wakes p a ∧
    (notify 0 k later t).2.extra = s.extra ∧
    ∀ j, j ≠ k → (notify 0 k later t).2.waiting j = s.waiting j := by
  unfold notify
  rw [pulse.after,AtomicNotify.empty]
  exact ⟨rfl,ite_eq_left rfl,(List.append_nil t.events).trans pulse.sent,pulse.state,
    fun j ne => (ite_eq_right ne).trans (pulse.other j ne)⟩

theorem Pulse.missed (reached : Pulse .afterNotify a k c s n t) :
    n = 0 ∧ t.events = s.events ∧ (enroll a k t).waiting k = [.blocking a] := by
  refine ⟨reached.result,reached.sent.trans (List.append_nil _),?_⟩
  simp [enroll,reached.after]

theorem Pulse.awakened (ok : Pulse p a k c s n t) :
    n = 1 ↔ p ≠ .afterNotify ∧ t.events = s.events ++ [.wake a] := by
  rw [ok.result,ok.sent]
  cases p <;> simp [count,wakes]

end JsProof.Test262.AtomicSignal
