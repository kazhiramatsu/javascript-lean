import Test262RegExpFactoryLoop

/-! Every earlier index still names its own live literal. This is
an induction over the loop semantics, independent of the two
indices a script chooses to compare. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open RegExpIterator (globalId)
open StringFlags (Realm)
open Arrays (Slot)

structure Cell (r : Realm) (a : ObjectId) (m : Nat) (i : ObjectId) : Prop where
  slot : Slot r.heap a m (.object i)
  live : r.heap.node i = some StringFlags.literal
  global : i ≠ globalId
  array : i ≠ a

def Distinct (r : Realm) (a : ObjectId) (n : Nat) :=
  ∀ m, m < n → ∃ i, Cell r a m i ∧
    ∀ k j, k < m → Slot r.heap a k (.object j) → j ≠ i

theorem next (old : Distinct r a n) (different : a ≠ globalId)
    (one : Advanced p a n r t) : Distinct t a (n+1) := by
  obtain ⟨q,i,s,h,made,byGlobal,byArray,wrote,_,_,_,_,fr⟩ := one.update
  have keep : ∀ k j, k < n → Slot r.heap a k (.object j) → Slot t.heap a k (.object j) := by
    intro k j small slot
    obtain ⟨o,node,d⟩ := slot
    exact (Arrays.slot_iff (fr _ different)).mpr ((wrote.earlier k _ small).mpr
      ⟨o,made.frame _ _ node,d⟩)
  have earlier : ∀ k j, k < n → Slot t.heap a k (.object j) → Cell r a k j := by
    intro k j small slot
    obtain ⟨l,c,_⟩ := old k small
    cases (keep _ _ small c.slot).unique slot
    exact c
  intro m idx
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ idx) with eq | less
  · subst m
    refine ⟨i,⟨(Arrays.slot_iff (fr _ different)).mpr wrote.slot,
      (fr _ byGlobal).trans ((wrote.frame _ byArray).trans made.receiver),byGlobal,byArray⟩,?_⟩
    intro k j small slot eq
    have was := (earlier k j small slot).live
    rw [eq,made.fresh] at was
    cases was
  · obtain ⟨l,c,uniq⟩ := old m less
    exact ⟨l,⟨keep _ _ less c.slot,
      (fr _ c.global).trans ((wrote.frame _ c.array).trans (made.frame _ _ c.live)),
      c.global,c.array⟩,fun k j small slot =>
        uniq k j small (earlier k j (Nat.lt_trans small less) slot).slot⟩

theorem Steps.distinct (run : Steps p a r n t) (ne : a ≠ globalId) : Distinct t a n := by
  induction run with
  | zero => exact fun _ lt => False.elim (Nat.not_lt_zero _ lt)
  | succ _ adv ih => exact next ih ne adv

theorem same_iff (good : Distinct t a n) (b : u < n) (c : v < n)
    (left : Slot t.heap a u (.object i)) (right : Slot t.heap a v (.object j)) :
    i = j ↔ u = v := by
  constructor
  · intro eq
    subst j
    rcases Nat.lt_trichotomy u v with lt | eq | gt
    · obtain ⟨_,slot,sep⟩ := good v c
      cases slot.slot.unique right
      exact False.elim (sep _ _ lt left rfl)
    · exact eq
    · obtain ⟨_,slot,sep⟩ := good u b
      cases slot.slot.unique left
      exact False.elim (sep _ _ gt right rfl)
  · intro eq
    subst v
    cases left.unique right
    rfl

end JsProof.Test262.RegExpFactory
