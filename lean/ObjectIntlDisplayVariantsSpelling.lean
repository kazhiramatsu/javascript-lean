import ObjectIntlDisplayCodeSyntax

/-!
Recover every subtag from a list joined with a single ASCII hyphen. Individual source words are lowercase, separator-free UTF-16 strings. Prove both round trip and a linear bound without expanding the product of the loops.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayVariants
open Values (Text)
open Language (lower parts)
open Canonical (suffix)

def plain (c : Nat) := decide (c ≠ 45 ∧ lower c = c ∧ c < 65536)
def word (w : Text) := decide (w.length ≤ 8) && w.all plain

abbrev Good (w : Text) := word w = true
def Words (ws : List Text) := ∀ w ∈ ws, Good w
def encode (l : Text) (ws : List Text) := l ++ suffix ws

theorem splitHead {w t : Text} {ws} (ok : w.all plain = true)
    (tail : parts t = ([],ws)) : parts (w ++ t) = (w,ws) := by
  induction w with
  | nil => exact tail
  | cons c cs ih =>
    rw [List.all_cons,plain,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.cons_append,parts,ih ok.2]
    dsimp only
    rw [ite_eq_right ok.1.1,ok.1.2.1]

theorem splitRest {ws} (ok : Words ws) : parts (suffix ws) = ([],ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have next := ih fun y h => ok y (.tail _ h)
    have read := splitHead ((Bool.and_eq_true _ _).mp (ok w (.head _))).2 next
    rw [suffix,parts,read]
    rfl

theorem roundTrip {l ws} (head : Good l) (ok : Words ws) :
    parts (encode l ws) = (l,ws) :=
  splitHead ((Bool.and_eq_true _ _).mp head).2 (splitRest ok)

theorem addSuffix (ws : List Text) (w : Text) :
    suffix (ws ++ [w]) = suffix ws ++ 45::w := by
  induction ws with
  | nil => change 45::(w ++ []) = 45::w; rw [List.append_nil]
  | cons x xs ih => rw [List.cons_append,suffix,ih,suffix,List.cons_append,List.append_assoc]

theorem accumulates (l : Text) (ws : List Text) (w : Text) :
    encode l (ws ++ [w]) = encode l ws ++ 45::w := by
  rw [encode,encode,addSuffix,List.append_assoc]

def units (s : Text) := s.all fun u => decide (u < 65536)

theorem goodUnits {w} (ok : Good w) : units w = true := by
  refine (Values.checked_all _ _).mpr fun c mem => ?_
  have checked := (Bool.and_eq_true _ _).mp ok
  have yes : plain c = true := (Values.checked_all _ _).mp checked.2 _ mem
  exact decide_eq_true (of_decide_eq_true yes).2.2

theorem suffixBound {ws} (ok : Words ws) :
    units (suffix ws) = true ∧ (suffix ws).length ≤ 9 * ws.length := by
  induction ws with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨pass,size⟩ := ih fun y m => ok y (.tail _ m)
    have head := ok x (.head _)
    refine ⟨?_,?_⟩
    · unfold units at pass ⊢
      have ready := goodUnits head
      unfold units at ready
      rw [suffix,List.all_cons,List.all_append,ready,pass]
      rfl
    · have w : x.length ≤ 8 := of_decide_eq_true ((Bool.and_eq_true _ _).mp head).1
      rw [suffix,List.length_cons,List.length_append,List.length_cons,Nat.mul_succ,
        Nat.add_comm x.length, Nat.add_assoc]
      exact Nat.add_le_add size (Nat.succ_le_succ w)

theorem bounded {l ws} (head : Good l) (ok : Words ws) (short : ws.length ≤ 12) :
    Strings.allowed (encode l ws) = true := by
  obtain ⟨ready,size⟩ := suffixBound ok
  have chars := goodUnits head
  have top : l.length ≤ 8 := of_decide_eq_true ((Bool.and_eq_true _ _).mp head).1
  unfold units at ready chars
  rw [Strings.allowed,encode,List.all_append,chars,ready,List.length_append,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨rfl,Nat.le_trans (Nat.add_le_add top (Nat.le_trans size (Nat.mul_le_mul_left 9 short))) (by decide)⟩

end JsProof.Objects.Intl.DisplayVariants
