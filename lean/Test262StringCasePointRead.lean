import Test262StringCasePointConvert
import Test262StringBracedLiteral

/-! One closed assertion. Split only at a line feed, consumed by the
composition rule. A leaf may include initial complete block comments
and a trailing single-line comment. Whitespace and comments use
explicit ASCII ranges to exclude hidden line separators. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePoint
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open StringBraced (eat untilByte point)

structure Test where
  direction : Direction
  input : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def leading (inside : Bool) : List Char → Option (List Char)
  | [] => none
  | '*' :: '/' :: cs => if inside then leading false cs else none
  | '/' :: '*' :: cs => if inside then leading true ('*' :: cs) else leading true cs
  | c :: cs =>
    if blank c || (inside && decide (32 ≤ c.toNat ∧ c.toNat < 127)) then leading inside cs
    else if inside then none else some (c :: cs)

def trailing : List Char → Bool
  | [] => true
  | '\n' :: cs | '\r' :: cs => cs.all blank
  | c :: cs => decide (c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat < 127)) && trailing cs

def comment (xs : List Char) : Bool :=
  match xs.dropWhile (fun c => c == ' ' || c == '\t') with
  | '/' :: '/' :: cs => trailing cs
  | rest => rest.all blank

def select (cs : List Char) : Option (Direction × List Char) := do
  if let some rest := eat ".toUpperCase()" cs then return (.upper,rest)
  return (.lower,← eat ".toLowerCase()" cs)

def parse (s : String) : Option Test := do
  let xs ← leading false (bytes s)
  let rest ← eat "assert.sameValue(String.fromCodePoint(0x" xs
  let (first,tail) ← untilByte ')' [] rest
  let (direction,rest) ← select tail
  let rest ← eat ".codePointAt(0), 0x" rest
  let (last,';' :: cs) ← untilByte ')' [] rest | none
  guard (comment cs)
  return ⟨direction,← point first,← point last⟩

end JsProof.Test262.StringCasePoint
