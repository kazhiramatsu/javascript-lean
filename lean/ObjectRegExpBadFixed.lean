import ObjectRegExpIdentifierDecode
import ObjectAssign

/-! A narrow syntax failure certificate for a fixed Unicode escape.
At most four letters, decimal digits or dots are allowed in the
candidate payload. This excludes braced and identity escapes in /u.
The missing or non-hex digit is a positive reason for rejection. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpBadFixed
open Values (Text)
open RegExpIdentifier (fixed)

def candidate (u : Nat) : Bool :=
  (48 ≤ u && u ≤ 57) || (65 ≤ u && u ≤ 90) || (97 ≤ u && u ≤ 122) || u == 46

def isHex (u : Nat) := (RegExpIdentifier.digit u).isSome

def four : Text → Bool
  | [a,b,c,d] => isHex a && isHex b && isHex c && isHex d
  | _ => false

def shape (p : Text) := p.all candidate && decide (p.length ≤ 4)

inductive Defect : Text → Prop where
  | short : p.length < 4 → Defect p
  | digit : RegExpIdentifier.fixed [a,b,c,d] = none → Defect [a,b,c,d]

theorem absent (bad : four [a,b,c,d] = false) :
    fixed [a,b,c,d] = none := by
  rw [four] at bad
  unfold isHex at bad
  rw [fixed]
  cases ha : RegExpIdentifier.digit a <;> cases hb : RegExpIdentifier.digit b <;> cases hc : RegExpIdentifier.digit c <;>
    cases hd : RegExpIdentifier.digit d <;> rw [ha,hb,hc,hd] at bad <;> first | rfl | cases bad

theorem fixed_digits (ok : fixed [a,b,c,d] = none) :
    four [a,b,c,d] = false := by
  rw [four]
  unfold isHex
  rw [fixed] at ok
  cases ha : RegExpIdentifier.digit a <;> cases hb : RegExpIdentifier.digit b <;> cases hc : RegExpIdentifier.digit c <;>
    cases hd : RegExpIdentifier.digit d <;> rw [ha,hb,hc,hd] at ok <;> first | rfl | cases ok

theorem reason (len : p.length ≤ 4) : four p = false ↔ Defect p := by
  constructor
  · intro bad
    match p with
    | [] | [_] | [_,_] | [_,_,_] => exact .short (by simp only [List.length_cons,List.length_nil] <;> decide)
    | [a,b,c,d] => exact .digit (absent bad)
    | _::_::_::_::_::_ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
        (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ len)))))
  · intro err
    cases err with
    | short lt =>
      match p with
      | [] | [_] | [_,_] | [_,_,_] => rfl
      | _::_::_::_::_ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ lt)))))
    | digit bad => exact fixed_digits bad

end JsProof.Objects.RegExpBadFixed
