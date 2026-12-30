import ObjectRegExpEscapeMembership

/-! In a non-Unicode pattern the input element is one code unit.
Both Unicode modes read a code point and advance by its encoded width.
The next element and the remaining input are unique in every mode. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Objects.EscapedClasses
open Values (Text)
open JsProof.RegExp.Property (Packed Block Atom text)
open RegExpFold (Alphabet)
open JsProof.Test262.Unicode (Ranges)


def headPoint : Alphabet → Text → Option Nat
  | .units => List.head?
  | .unicode | .sets => fun s => s.codePointAt 0

def consumed : Alphabet → Nat → Text
  | .units => fun n => [n]
  | .unicode | .sets => Text.encode

structure Step (m : Alphabet) (s : Text) (n : Nat) (rest : Text) : Prop where
  first : headPoint m s = some n
  split : s = consumed m n ++ rest

theorem no_step (seen : Step m [] n rest) : False := by
  have h := seen.first
  cases m <;> cases h

theorem cancel (zs : Text) (h : zs ++ xs = zs ++ ys) : xs = ys := by
  induction zs with
  | nil => exact h
  | cons _ _ ih => exact ih (List.cons.inj h).2

theorem Step.unique (a : Step m s u l) (b : Step m s v r) : u = v ∧ l = r := by
  have h := Option.some.inj (a.first.symm.trans b.first)
  cases h
  exact ⟨rfl,cancel _ (a.split.symm.trans b.split)⟩

structure Escape where
  kind : Kind
  negative : Bool
  deriving Lean.ToExpr, DecidableEq, Repr

def Escape.flip (e : Escape) : Escape := ⟨e.kind,!e.negative⟩
def Escape.atom (e : Escape) : Atom := ⟨e.kind.table,e.negative⟩
def Escape.includes (e : Escape) (n : Nat) : Prop :=
  n < 0x110000 ∧ e.kind.test n = !e.negative

theorem Escape.member (e : Escape) (n : Nat) :
    e.atom.accepts n ↔ e.includes n := by
  change (_ ∧ e.kind.table.contains n = !e.negative) ↔ _
  rw [e.kind.direct]
  exact Iff.rfl

theorem Escape.disjoint (e : Escape) (no : e.flip.includes n) (yes : e.includes n) : False := by
  have contradiction : (!(!e.negative)) = !e.negative := no.2.symm.trans yes.2
  cases h : e.negative <;> rw [h] at contradiction <;> cases contradiction

theorem Escape.surrogates (e : Escape) (h : e.includes n) (lo : 0x10000 ≤ n)
    (pair : Text.SurrogatePair a b) : e.includes a ∧ e.includes b := by
  have base := (e.member _).mpr h
  have neg := (e.kind.no_supplementary lo h.1).symm.trans base.2
  have small : 0xdc00 ≤ 0xe000 := by decide
  have cap : 0xe000 ≤ 0x110000 := by decide
  have up := Nat.lt_of_lt_of_le pair.2.1 small
  apply And.intro
  · exact (e.member _).mp ⟨Nat.lt_of_lt_of_le up cap,(e.kind.no_surrogate pair.1 up).trans neg⟩
  · exact (e.member _).mp ⟨Nat.lt_of_lt_of_le pair.2.2.2 cap,
      (e.kind.no_surrogate (Nat.le_trans (by decide) pair.2.2.1) pair.2.2.2).trans neg⟩

end JsProof.Objects.EscapedClasses
