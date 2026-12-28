import Test262RegExpFlagRowsStep

/-! Concatenate arbitrary valid and invalid flag requests. Proofs
compose without evaluating a repeatedly growing heap in the parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagRows
open StringFlags (Realm)
open RegExpUnicodeError (Extends start)

abbrev Program := List Row
def check (p : Program) := p.all verify

inductive Ran : Realm → Program → Realm → Prop where
  | nil : Ran r [] r
  | more : Step r x → Ran (advance r x) xs t → Ran r (x :: xs) t

def cost : Program → Nat
  | [] => 0
  | .create _ :: rest => 1 + cost rest
  | .raises _ :: rest => 2 + cost rest

theorem Ran.growth {r t : Realm} (run : Ran r xs t) :
    t.heap.nodes.length = r.heap.nodes.length + cost xs := by
  induction run with
  | nil => rfl
  | @more r x xs t _ _ ih =>
    rw [ih]
    cases x with
    | create =>
      simp only [advance,StringFlags.create,Objects.Heap.allocate,
        List.length_append,List.length_singleton,cost,Nat.add_assoc]
    | raises => rw [cost,← Nat.add_assoc];exact congrArg (· + cost xs) (RegExpUnicodeError.allocated _).2

theorem Ran.frame {r t : Realm} (run : Ran r xs t) (old : r.heap.node i = some o) :
    t.heap.node i = some o := by
  induction run with
  | nil => exact old
  | more _ _ ih => exact ih (RegExpFlagRows.frame _ old)

theorem slot {r : Realm} (x : Row) (old : r.heap.node i = some o) :
    StringFlags.original (advance r x).scope i = StringFlags.original r.scope i := by
  cases x with
  | raises => rfl
  | create f =>
    let j := (StringFlags.create r f).1
    have fresh : r.heap.node j = none := (StringFlags.fresh r f).1
    have diff : (j == i) = false := by
      apply Bool.eq_false_iff.mpr
      intro same
      rw [Nat.eq_of_beq_eq_true same,old] at fresh
      cases fresh
    change (List.find? (fun p : Objects.ObjectId × Values.Text => p.1 == i)
      ((j,f) :: r.scope.slots)).map Prod.snd = _
    rw [List.find?_cons]
    dsimp only
    rw [diff]
    rfl

theorem Ran.slots {r t : Realm} (run : Ran r xs t) (old : r.heap.node i = some o) :
    StringFlags.original t.scope i = StringFlags.original r.scope i := by
  induction run with
  | nil => rfl
  | more _ _ ih => exact (ih (RegExpFlagRows.frame _ old)).trans (slot _ old)

theorem Ran.append (a : Ran r xs t) (b : Ran t ys u) : Ran r (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | more first _ ih => exact .more first (ih b)

theorem sequence {r : Realm} (known : Extends r.heap) (ok : check xs = true) :
    ∃ t, Ran r xs t ∧ Extends t.heap := by
  unfold check at ok
  induction xs generalizing r with
  | nil => exact ⟨r,.nil,known⟩
  | cons x xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨yes,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨t,run,later⟩ := ih (preserved known x) tail
    exact ⟨t,.more (step known yes) run,later⟩

def initial : Realm := ⟨RegExpInvalid.initial,{}⟩

def Verified (xs : Program) := ∃ t, Ran initial xs t ∧ Extends t.heap

theorem verified (ok : check xs = true) : Verified xs :=
  sequence start ok

end JsProof.Test262.RegExpFlagRows
