import ObjectRegExpSweepTrace
import Test262UnicodeNames

/-! Non-Unicode IdentityEscape in a constructor pattern. Restrict
the second SourceCharacter to printable ASCII outside ID_Continue.
The dollar sign is an IdentifierPart but is outside UnicodeIDContinue.
The subject need not have distinct characters. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPunctuation
open Values (Text)
open Test262.Unicode (idContinue follow)
open RegExpCore (Class Hit Scanned)
open RegExpSweep (code hit)
open Strings.WordPattern (At)

def punctuation (u : Nat) :=
  decide (32 ≤ u ∧ u < 127) && !(idContinue.contains u)

theorem dollar : follow 36 = true ∧ idContinue.contains 36 = false ∧
    punctuation 36 = true ∧ punctuation 95 = false := ⟨rfl,rfl,rfl,rfl⟩

def singleton (u : Nat) : Class := ⟨[.atom (.literal u)],false⟩

def decode : Text → Text → Option Class
  | [92,u],[103] => if punctuation u then some (singleton u) else none
  | _,_ => none

theorem decode_iff : decode s f = some c ↔
    ∃ u, s = [92,u] ∧ f = [103] ∧ 32 ≤ u ∧ u < 127 ∧
      idContinue.contains u = false ∧ c = singleton u := by
  constructor
  · intro ok
    unfold decode at ok
    split at ok
    next u =>
      split at ok
      next yes =>
        cases ok
        obtain ⟨bounds,id⟩ := Bool.and_eq_true_iff.mp yes
        exact ⟨u,rfl,rfl,(of_decide_eq_true bounds).1,(of_decide_eq_true bounds).2,
          (by cases found : idContinue.contains u with
          | false => rfl
          | true => rw [found] at id;cases id),rfl⟩
      next => cases ok
    next => cases ok
  · rintro ⟨u,rfl,rfl,lo,hi,id,rfl⟩
    rw [decode,punctuation,decide_eq_true (And.intro lo hi),id];rfl

theorem accepts (u v : Nat) : (singleton u).accepts false v = decide (v = u) := by
  change ((decide (v = u) || (false && _)) || false) = _
  cases decide (v = u) <;> rfl

theorem earliest (atIndex : At s k u) (i : Nat) :
    ∃ j tail, j ≤ i+k ∧ Scanned (code (singleton u) true) i s (some (hit j u tail)) := by
  induction atIndex generalizing i with
  | @head u xs =>
    refine ⟨i,xs,Nat.le_refl _,.found ?_⟩
    change (if (singleton u).accepts false u then _ else none) = _
    rw [accepts,decide_eq_true rfl];rfl
  | @tail xs k u v _ ih =>
    by_cases same : v = u
    · subst v
      refine ⟨i,xs,Nat.le_add_right _ _,.found ?_⟩
      change (if (singleton u).accepts false u then _ else none) = _
      rw [accepts,decide_eq_true rfl];rfl
    · obtain ⟨j,tail,le,yes⟩ := ih (i+1)
      rw [Nat.succ_add] at le
      refine ⟨j,tail,le,.retry ?_ rfl yes⟩
      change (if (singleton u).accepts false v then _ else none) = _
      rw [accepts,decide_eq_false same];rfl

theorem cursor (c : Class) (small : n ≤ ArraySearch.limit) :
    (code c true).start (.ofNat n) = n := ArraySearch.length_nat small

theorem present (atIndex : At s k u) :
    ∃ a : Hit, a.start.index ≤ k ∧ a.full = .primitive (.text [u]) ∧
      (code (singleton u) true).Selected s (.ofNat 0) (some a) := by
  obtain ⟨j,tail,le,yes⟩ := earliest atIndex 0
  rw [Nat.zero_add] at le
  refine ⟨hit j u tail,le,?_,?_⟩
  · change Value.primitive (.text ((u::tail).take (j+1-j))) = _
    rw [Nat.add_sub_cancel_left];rfl
  · have start : (code (singleton u) true).start (.ofNat 0) = 0 :=
      cursor _ (Nat.zero_le _)
    unfold RegExpCore.Code.Selected
    dsimp only
    rw [start,ite_eq_left (Nat.zero_le _)]
    exact yes

end JsProof.Objects.RegExpPunctuation
