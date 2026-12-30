import ObjectRegExpFoldData
import ObjectRegExpCanonical

/-! Unicode simple case folding is length preserving over code points. C and
S mappings each contribute one code point. A missing entry leaves its
input unchanged. Keep the Unicode versions separate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace JsProof.Objects.RegExpSimple
open Strings.Casing (Table Maps)

inductive Edition where
  | v16 | v17
  deriving Repr, Lean.ToExpr, DecidableEq

def table : Edition → Table
  | .v16 => ucd16
  | .v17 => ucd17

def one : Table → Bool
  | .empty => true
  | .node _ _ _ _ tail left right => tail.isEmpty && one left && one right

theorem single {t : Table} (ok : one t = true) (n : Nat) : (t.read n).length = 1 := by
  induction t with
  | empty => rfl
  | node lo hi base alternate tail left right ihl ihr =>
    obtain ⟨pair,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨empty,l⟩ := Bool.and_eq_true_iff.mp pair
    cases tail with
    | cons => cases empty
    | nil =>
      rw [Table.read]
      split
      next => exact ihl l
      next =>
        split
        next => exact ihr r
        next =>
          split
          next => rfl
          next => rfl

theorem well (e : Edition) : (table e).valid 0 0x110000 = true ∧ one (table e) = true := by
  cases e <;> exact ⟨rfl,rfl⟩

def fold (e : Edition) (n : Nat) := ((table e).read n).headD n

theorem mapped (e : Edition) (n : Nat) : (table e).read n = [fold e n] := by
  have count := single (well e).2 n
  unfold fold
  cases found : (table e).read n with
  | nil => rw [found] at count; cases count
  | cons x tail =>
    cases tail with
    | nil => rfl
    | cons => rw [found] at count; cases count

theorem fold_iff : fold e n = k ↔ Maps (table e) n [k] := by
  rw [← Strings.Casing.read_iff (well e).1,mapped]
  exact ⟨fun h => congrArg (fun x => [x]) h,fun h => (List.cons.inj h).1⟩

theorem bounded (e : Edition) (ok : n < 0x110000) : fold e n < 0x110000 := by
  have all := Table.bounded (well e).1 ok
  rw [mapped] at all
  exact all _ (.head _)

def compatible (e : Edition) : Nat → Bool
  | 0 => true
  | n+1 => decide (fold e n = RegExpFold.simple n) && compatible e n

theorem equal_below (ok : compatible e n = true) (small : k < n) :
    fold e k = RegExpFold.simple k := by
  induction n with
  | zero => cases small
  | succ n ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt | eq
    · exact ih rest lt
    · subst k; exact of_decide_eq_true here

theorem restricted (e : Edition) (ok : RegExpFold.Allowed n) :
    fold e n = RegExpFold.simple n := by
  rcases ok with ascii | longS | kelvin
  · apply equal_below _ ascii
    cases e <;> rfl
  · subst n; cases e <;> rfl
  · subst n; cases e <;> rfl

end JsProof.Objects.RegExpSimple
