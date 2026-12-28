import ObjectRegExpIdentifierDecode
import ObjectRegExpPointClass

/-! ECMA-262 (2025) §22.2.1.7. Raw SourceCharacters and two
adjacent fixed Unicode escapes may contribute a single character.
A braced escape ends at its own closing brace. NUL is valid only
with the DecimalDigit exclusion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCharacter
open Values (Text)
open RegExpIdentifier (point fixed brace pair_escape)

def escaped (inClass : Bool) : Text → Option (Nat × Text)
  | 117 :: tail => point true (92 :: 117 :: tail)
  | 48 :: tail => do
    guard (!tail.head?.any (fun d => 48 ≤ d && d ≤ 57))
    return (0,tail)
  | 120 :: x :: y :: tail => do return (16 * (← RegExpIdentifier.digit x) + (← RegExpIdentifier.digit y),tail)
  | 116 :: tail => some (9,tail)
  | 110 :: tail => some (10,tail)
  | 118 :: tail => some (11,tail)
  | 102 :: tail => some (12,tail)
  | 114 :: tail => some (13,tail)
  | 98 :: tail => if inClass then some (8,tail) else none
  | c :: tail => do
    guard ([94,36,92,46,42,43,63,40,41,91,93,123,125,124,47].contains c ||
      (inClass && c == 45))
    return (c,tail)
  | [] => none

def ordinary (inClass : Bool) (c : Nat) :=
  if inClass then ![91,93,45].contains c
  else ![94,36,46,42,43,63,40,41,91,93,123,125,124,47].contains c

def read (inClass : Bool) : Text → Option (Nat × Text)
  | [] => none
  | 92 :: tail => escaped inClass tail
  | c :: cs => if ordinary inClass c then point true (c :: cs) else none

theorem fixed_pair (first : fixed (c :: rest) = some (u,92 :: 117 :: more))
    (valid : c ≠ 123) (second : fixed more = some (v,tail)) (pair : Text.SurrogatePair u v)
    (inClass : Bool) :
    read inClass (92 :: 117 :: c :: rest) = some (Text.pairPoint u v,tail) := by
  change point true (92 :: 117 :: c :: rest) = _
  rw [point]
  · rw [first]
    exact congrArg some (pair_escape second pair)
  · exact fun _ _ eq => valid (List.cons.inj eq).1

theorem braced (beginHex : RegExpIdentifier.digit c = some d) (done : brace d cs = some (v,tail))
    (inClass : Bool) :
    read inClass (92 :: 117 :: 123 :: c :: cs) = some (v,tail) := by
  change (do brace (← RegExpIdentifier.digit c) cs) = _
  rw [beginHex]
  exact done

theorem split_escapes (b : Bool) (xs : Text) :
    read b ([92,117,123,100,56,48,48,125] ++ [92,117,100,99,48,48] ++ xs) =
      some (0xd800,[92,117,100,99,48,48] ++ xs) := rfl

theorem nul_digit (d : Nat) (tail : Text) (small : d < 10) (b : Bool) :
    read b (92 :: 48 :: (48+d) :: tail) = none := by
  change (do
    guard (!(decide (48 ≤ 48+d) && decide (48+d ≤ 57)))
    some (0,(48+d) :: tail)) = _
  have bound : 48+d ≤ 57 := Nat.add_le_add_left (Nat.le_of_lt_succ small) 48
  rw [decide_eq_true (Nat.le_add_right _ _),decide_eq_true bound]
  rfl

end JsProof.Objects.RegExpCharacter
