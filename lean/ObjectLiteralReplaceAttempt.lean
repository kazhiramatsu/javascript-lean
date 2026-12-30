import ObjectStringReplace
import ObjectRegExpSearch

/-! Literal regular expressions with no captures, flags g and no
folding, interpreted as UTF-16 units. An empty word compiles as the
empty non-capturing alternative. This module starts at the pattern AST.
It does not treat arbitrary regex source as a sequence of literals. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)

def unit (u : Nat) : RegExpCore.Class := ⟨[.atom (.literal u)],false⟩

def pattern : Text → Pattern
  | [] => .empty
  | u::us => .seq (.one (unit u)) (pattern us)

def code (q : Text) : Code := ⟨pattern q,0,true,false,false⟩

def entry (s q : Text) (i : Nat) : Hit :=
  ⟨initial i (s.drop i),initial (i+q.length) (s.drop (i+q.length))⟩

theorem unit_iff (u v : Nat) :
    (unit u).accepts false v = true ↔ v = u := by
  change ((decide (v = u) || (false && _)) || false) = true ↔ _
  rw [Bool.false_and,Bool.or_false,Bool.or_false,decide_eq_true_eq]

theorem step (u v : Nat) (tail xs : Text) (i : Nat) :
    (code (u::tail)).attempt i (v::xs) =
      if (unit u).accepts false v then (code tail).attempt (i+1) xs else none := rfl

theorem consume (q tail : Text) (i : Nat) :
    (code q).attempt i (q ++ tail) = some (initial (i+q.length) tail) := by
  induction q generalizing i with
  | nil => rfl
  | cons u us ih =>
    rw [List.cons_append,step,ite_eq_left ((unit_iff u u).mpr rfl),ih,List.length_cons]
    rw [Nat.add_right_comm i 1 us.length]
    rfl

theorem shape {q xs : Text} {i : Nat} {z : RegExpCore.Cursor}
    (done : (code q).attempt i xs = some z) :
    q.length ≤ xs.length ∧ xs.take q.length = q := by
  induction q generalizing i xs with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons u us ih =>
    cases xs with
    | nil => cases done
    | cons v tail =>
      rw [step] at done
      split at done
      next yes =>
        have eq := (unit_iff _ _).mp yes
        subst v
        obtain ⟨small,front⟩ := ih done
        exact ⟨Nat.succ_le_succ small,congrArg (List.cons u) front⟩
      · cases done

variable {s q : Text} {i : Nat}

theorem hit (ok : At s q i) :
    (code q).attempt i (s.drop i) = some (entry s q i).stop := by
  have exactPrefix := List.take_append_drop q.length (s.drop i)
  rw [ok.2,List.drop_drop] at exactPrefix
  rw [← exactPrefix,consume]
  rfl

theorem miss (within : i ≤ s.length) (no : ¬At s q i) :
    (code q).attempt i (s.drop i) = none := by
  cases t : (code q).attempt i (s.drop i) with
  | none => rfl
  | some z =>
    obtain ⟨size,want⟩ := shape t
    rw [List.length_drop] at size
    exact False.elim (no ⟨Nat.le_trans (Nat.add_le_add_left size i)
      (Nat.le_of_eq (Nat.add_sub_of_le within)),want⟩)

end JsProof.Objects.LiteralReplace
