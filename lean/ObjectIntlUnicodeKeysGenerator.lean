import ObjectIntlUnicodeKeysIndex
import ObjectGeneratorValidate

/-!
A suspended generator stores the counters at yield, before either ++.
The first subsequent next resumes the inner loop. Both loop bounds,
the String exotic reads and string concatenation are checked on each step.
The terminal next observes completion, and subsequent next calls stay done.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.UnicodeKeys
open Values (Text)
open Generator (Phase Steps Resumed)
open StringIndex (property data)
open Assign (indexKey)
open Options (ascii)

inductive State where
  | fresh
  | paused (i j : Nat)
  | done

def State.phase : State → Phase
  | .fresh => .suspendedStart
  | .paused .. => .suspendedYield
  | .done => .completed

def State.cursor : State → Nat × Nat
  | .fresh => (0,0)
  | .paused i j => next i j
  | .done => (36,0)

def before : Nat → State
  | 0 => .fresh
  | n+1 => .paused (index n).1 (index n).2

theorem cursor (n : Nat) : (before n).cursor = index n := by
  cases n with
  | zero => rfl
  | succ n => exact advance n

def letterAt (s : Text) (i : Nat) : Option Text := do
  let .data (.primitive (.text t)) _ _ _ ← property s (indexKey i) | none
  return t

def pull (i j : Nat) : Option (Completion (Option Text) × State) := do
  if i ≥ roster.length then return (.normal none,.done)
  guard (j < alphabet.length)
  let firstUnit ← letterAt roster i
  let lastUnit ← letterAt alphabet j
  return (.normal (some (firstUnit ++ lastUnit)),.paused i j)

def machine : Steps Unit State State (Option Text) where
  slot s i := if i = 0 then .present () s.phase s else .noState
  done _ _ := some (.normal none,.done)
  start _ hit := pull hit.context.cursor.1 hit.context.cursor.2

def Step (s : State) (v : Option Text) (t : State) :=
  Resumed machine s () (.object 0) (.normal v,t)

theorem ready (n : Nat) : Generator.Valid (machine.slot (before n)) () (.object 0)
    ⟨0,(before n).phase,before n⟩ :=
  ⟨rfl,rfl,by cases n <;> intro eq <;> cases eq⟩

theorem read (n : Nat) (small : n < 936) :
    pull (index n).1 (index n).2 = some (.normal (some (key n)),before (n+1)) := by
  obtain ⟨active,withinRow⟩ := within small
  have a : letterAt roster (index n).1 = some [first (index n).1] := by
    rw [letterAt,first_at active]
    rfl
  have b : letterAt alphabet (index n).2 = some [second (index n).2] := by
    rw [letterAt,second_at withinRow]
    rfl
  have ok : ¬(index n).1 ≥ roster.length := Nat.not_le_of_lt active
  have col : (index n).2 < alphabet.length := withinRow
  rw [pull,ite_eq_right ok]
  rw [show guard ((index n).2 < alphabet.length) = some () from ite_eq_left col]
  dsimp only [Bind.bind,Option.bind]
  rw [a]
  dsimp only [Option.bind]
  rw [b]
  rfl

theorem yielded {n : Nat} (small : n < 936) :
    Step (before n) (some (key n)) (before (n+1)) := by
  apply Generator.Resumed.enter (ready n) (by cases n <;> intro eq <;> cases eq)
  change pull (before n).cursor.1 (before n).cursor.2 = _
  rw [cursor]
  exact read n small

theorem finished : Step (before 936) none .done := by
  apply Generator.Resumed.enter (ready 936) (by intro eq;cases eq)
  change pull (before 936).cursor.1 (before 936).cursor.2 = _
  rw [cursor]
  rfl

theorem closed : Step .done none .done := Generator.resume_iff.mp rfl

theorem premature {n : Nat} (small : n < 936) (t : State) :
    ¬ Step (before n) none t := by
  intro early
  have bad := Generator.Resumed.unique (yielded small) early
  cases bad

inductive Sequence : Nat → Nat → Prop where
  | done : Step (before n) none .done → Sequence n 0
  | more : Step (before n) (some (key n)) (before (n+1)) →
      Sequence (n+1) remaining → Sequence n (remaining+1)

theorem sequence {n remaining} (count : n + remaining = 936) : Sequence n remaining := by
  induction remaining generalizing n with
  | zero => rw [Nat.add_zero] at count; exact count.symm ▸ finishedDone
  | succ remaining ih =>
    rw [Nat.add_succ,← Nat.succ_add] at count
    have active : n < 936 := count ▸ Nat.le_add_right _ _
    exact .more (yielded active) (ih count)
where
  finishedDone : Sequence 936 0 := .done finished

end JsProof.Objects.Intl.UnicodeKeys
