import Test262RegExpUnicodeErrorRealm

/-! Every row must throw. Checking several rows does not reset
the realm, consume later rows after an unsupported assertion, or
allow an early throw to satisfy the next assert.throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeError
open Objects.RegExpFault (Input)
open StringScripts (World)

abbrev Program := List Input

inductive Ran : World → Program → World → Prop where
  | nil : Ran h [] h
  | cons : Step h x → Ran (next h).2 xs u → Ran h (x :: xs) u

theorem allocated (h : World) :
    (next h).1 = h.nodes.length + 1 ∧ (next h).2.nodes.length = h.nodes.length + 2 := by
  simp only [next,prior,Objects.Heap.allocate,List.length_append,List.length_singleton]
  exact ⟨True.intro,True.intro⟩

theorem Ran.growth (steps : Ran h xs u) : u.nodes.length = h.nodes.length + 2*xs.length := by
  induction steps with
  | nil => rfl
  | @cons h x xs u _ _ ih =>
    rw [ih,(allocated h).2,List.length_cons,Nat.mul_succ,← Nat.add_assoc,
      Nat.add_right_comm]

theorem Ran.frame (steps : Ran h xs u) (old : h.node i = some o) :
    u.node i = some o := by
  induction steps with
  | nil => exact old
  | cons _ _ ih => exact ih (Objects.Heap.allocate_preserves
      (Objects.Heap.allocate_preserves old _) _)

theorem Ran.append (a : Ran h xs t) (b : Ran t ys u) : Ran h (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons first _ ih => exact .cons first (ih b)

def check (xs : Program) := xs.all checkOne
def Verified (xs : Program) := ∃ u, Ran RegExpInvalid.initial xs u

theorem sequence (known : Extends h) (ok : check xs = true) : ∃ u, Ran h xs u ∧ Extends u := by
  unfold check at ok
  induction xs generalizing h with
  | nil => exact ⟨h,.nil,known⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨u,run,later⟩ := ih (preserved known) rest
    exact ⟨u,.cons (step known first) run,later⟩

theorem verified (ok : check xs = true) : Verified xs := by
  obtain ⟨u,run,_⟩ := sequence start ok
  exact ⟨u,run⟩

end JsProof.Test262.RegExpUnicodeError
