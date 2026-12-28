import Test262ForInOrderHistory
import Test262ForInOrderBridge

/-!
For every choice of the stored values the initial snapshot
yields p1, p2 and p3 exactly once. An assignment to p4 during the
first visit is a real set operation on the target. It has no effect
on the names emitted in this enumeration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInOrder
open GeneratorMeta (ascii key num flag str Store)
open JsProof.Values (Text)
open JsProof.Objects.Properties (Fields Applied)
open JsProof.Objects.ForIn (still run Walk budget)

def seed (a b c : Objects.Value) : Entries :=
  [(ascii "p1",a),(ascii "p2",b),(ascii "p3",c)]

def addition (a b c v : Objects.Value) : Plan :=
  { own := seed a b c, late := some (ascii "p1",ascii "p4",v) }

def first : Text := ascii "p1"

def tail : List Text := [ascii "p2",ascii "p3"]

def afterFirst : Objects.ForIn.Cursor := {base := some 0,seen := [first],todo := some tail}

variable (a b c v : Objects.Value)

def before := initial (addition a b c v)

def owner := literal {prototype := some 2} (seed a b c)

def inserted := Objects.ForIn.added (before a b c v) 0 (owner a b c) (ascii "p4") (.fresh v)

theorem plain : (before a b c v).Acyclic := by
  apply Objects.Heap.acyclic_of_rank (fun i => if i < 2 then 1 else 0)
  intro i j o node link
  match i with
  | 0 => cases node; cases link; exact (by decide : 0 < 1)
  | 1 => cases node; cases link; decide
  | 2 => cases node; cases link
  | 3 => cases node; cases link
  | 4 => cases node; cases link
  | n+5 =>
    have bound : n+5 < 5 := Objects.Heap.node_lt node
    exact False.elim (Nat.not_le_of_lt bound (Nat.le_add_left _ _))

theorem own_keys :
    Objects.ForIn.Step (before a b c v) (Objects.ForIn.start 0) (.emit first afterFirst) ∧
    Walk still (before a b c v) afterFirst tail (before a b c v) :=
  ⟨Objects.ForIn.step_iff.mp rfl,Objects.ForIn.sound (fuel := 5) rfl⟩

theorem changed_once :
    Walk (act (addition a b c v)) (before a b c v) (Objects.ForIn.start 0)
      (first::tail) (inserted a b c v) ∧
    Walk still (before a b c v) (Objects.ForIn.start 0) (first::tail) (before a b c v) ∧
    first ∉ tail := by
  obtain ⟨step,rest⟩ := own_keys a b c v
  apply Objects.ForIn.insert_after_first (d := .fresh v) (o := owner a b c)
    (k := ascii "p4") (plain a b c v) rfl rfl step rest
  · change (if first = first then write (before a b c v) (ascii "p4") v
      else some (before a b c v)) = _
    rw [ite_eq_left rfl]
    rfl
  · intro other ne
    change (if other = first then _ else _) = _
    rw [ite_eq_right ne]

theorem changed_state :
    (inserted a b c v).node 0 = some ((owner a b c).put (key "p4") (.fresh v)) ∧
    ((owner a b c).put (key "p4") (.fresh v)).own (key "p4") = some (.fresh v) :=
  ⟨Objects.Heap.node_setNode (h := before a b c v) (i := 0) (old := owner a b c) rfl _,
   Objects.Object.own_put _ _ _⟩

end JsProof.Test262.ForInOrder
