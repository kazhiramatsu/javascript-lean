import ObjectRegExpViolation
import ObjectRegExpEscape

/-! ECMA-262 (2025) §22.2.1. Sufficient violations for a whole
single escape in Unicode mode. A decimal escape cannot reference
a capture in such a pattern. The permitted single-character forms
differ between an atom and a class. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpStrict
open Test262.RegExpSyntax (Chars)
open Test262.Negative.RegExp (Legacy)
local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

def alpha (c : Char) := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def standalone (inside : Bool) (c : Char) :=
  RegExpEscape.syntaxOrSolidus c.toNat ||
  ['0','f','n','r','t','v','b','d','D','s','S','w','W'].contains c ||
  (if inside then c == '-' else c == 'B')

def misplaced (cs : Chars) : Bool :=
  match cs with
  | '{' :: tail => tail.head? == some '}' || !tail.contains '}'
  | _ => decide (cs.length < 4)

inductive Missing : Chars → Prop where
  | fixed {xs : Chars} : xs.head? ≠ some '{' → xs.length < 4 → Missing xs
  | empty : Missing ('{' :: '}' :: xs)
  | close : xs.contains '}' = false → Missing ('{' :: xs)

theorem misplaced_sound (ok : misplaced cs = true) : Missing cs := by
  cases cs with
  | nil => exact .fixed (by decide) (by decide)
  | cons c xs =>
    by_cases brace : c = '{'
    · subst c
      cases xs with
      | nil => exact .close rfl
      | cons d rest =>
        by_cases closer : d = '}'
        · subst d;exact .empty
        · change ((decide (d = '}')) || !(d :: rest).contains '}') = true at ok
          rw [decide_eq_false closer,Bool.false_or,Bool.not_eq_true'] at ok
          exact .close ok
    · refine .fixed (fun h => brace (Option.some.inj h)) ?_
      unfold misplaced at ok
      split at ok
      next _ eq => cases eq;exact False.elim (brace rfl)
      next => exact of_decide_eq_true ok

inductive Broken (inside : Bool) : Chars → Legacy → Prop where
  | digit : JsProof.digit c = true → c ≠ '0' → Broken inside [c] .decimalEscape
  | single : standalone inside c = false → Broken inside [c] .identityEscape
  | zero : JsProof.digit c = true → Broken inside ['0',c] .decimalEscape
  | control : alpha c = false → Broken inside ['c',c] .controlEscape
  | hex {xs : Chars} : xs.length < 2 → Broken inside ('x' :: xs) .identityEscape
  | unicode : Missing xs → Broken inside ('u' :: xs) .identityEscape

def bare (inside : Bool) (c : Char) : Option Legacy :=
  if JsProof.digit c = true ∧ c ≠ '0' then some .decimalEscape
  else if standalone inside c then none else some .identityEscape

def broken (inside : Bool) : Chars → Option Legacy
  | 'x' :: xs => if xs.length < 2 then some .identityEscape else none
  | 'u' :: xs => if misplaced xs then some .identityEscape else none
  | ['c',c] => if alpha c then none else some .controlEscape
  | ['0',c] => if JsProof.digit c then some .decimalEscape else none
  | [c] => bare inside c
  | _ => none

theorem found (ok : broken b cs = some k) : Broken b cs k := by
  unfold broken at ok
  split at ok
  next xs =>
    split at ok
    next short => cases ok;exact .hex short
    next => cases ok
  next xs =>
    split at ok
    next short => cases ok;exact .unicode (misplaced_sound short)
    next => cases ok
  next c =>
    split at ok
    next => cases ok
    next no => cases ok;exact .control (Bool.eq_false_iff.mpr no)
  next c =>
    split at ok
    next digit => cases ok;exact .zero digit
    next => cases ok
  next c =>
    rw [bare] at ok
    split at ok
    next digit => cases ok;exact .digit digit.1 digit.2
    next =>
      split at ok
      next => cases ok
      next no => cases ok;exact .single (Bool.eq_false_iff.mpr no)
  next => cases ok

inductive Escape : Chars → Legacy → Prop where
  | atom : Broken false xs k → Escape ('\\' :: xs) k
  | bracket : Broken true xs k → Escape ('[' :: '\\' :: (xs ++ [']'])) k

def escape : Chars → Option Legacy
  | '\\' :: xs => broken false xs
  | '[' :: '\\' :: xs => match xs.reverse with
    | ']' :: rev => broken true rev.reverse
    | _ => none
  | _ => none

theorem escaped (ok : escape cs = some k) : Escape cs k := by
  unfold escape at ok
  split at ok
  next xs => exact .atom (found ok)
  next xs =>
    split at ok
    next rev eq =>
      have same := congrArg List.reverse eq
      rw [List.reverse_reverse,List.reverse_cons] at same
      rw [same];exact .bracket (found ok)
    next => cases ok
  next => cases ok

theorem contexts :
    standalone false 'B' = true ∧ standalone true 'B' = false ∧
    standalone false '-' = false ∧ standalone true '-' = true ∧
    standalone true 'b' = true ∧ standalone false 'b' = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Objects.RegExpStrict
