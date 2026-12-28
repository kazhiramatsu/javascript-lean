import ObjectRegExpEntry
import Test262RegExpScan

/-! Restricted forward character-set reader. A malformed or descending
range is rejected. A class escape is never interpreted as a range
endpoint. Only a finite subset of identity and control escapes is used. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSyntax
open Objects.RegExpCore (Pattern Class Member)

abbrev Chars := List Char
abbrev Reader (α : Type) := Chars → Option (α × Chars)

def escaped : Char → Option Member
  | 'w' => some (.atom .wordChar)
  | 'W' => some (.except (.atom .wordChar))
  | 'd' => some (.atom .digit)
  | 'D' => some (.except (.atom .digit))
  | 's' => some .space
  | 'S' => some (.except .space)
  | 'n' => some (.atom (.literal 10))
  | 'r' => some (.atom (.literal 13))
  | 't' => some (.atom (.literal 9))
  | 'v' => some (.atom (.literal 11))
  | 'f' => some (.atom (.literal 12))
  | c => if (bytes "^$\\.*+?()[]{}|-").contains c
      then some (.atom (.literal c.toNat)) else none

def part : Reader Member
  | '\\' :: c :: rest => do return (← escaped c,rest)
  | '\\' :: _ | ']' :: _ | [] => none
  | c :: rest => some (.atom (.literal c.toNat),rest)

def interval (x : Member) : Reader Member
  | '-' :: ']' :: rest => some (x,'-' :: ']' :: rest)
  | '-' :: tail => do
    let .atom (.literal lo) := x | none
    let (.atom (.literal hi),tail) ← part tail | none
    guard (lo ≤ hi)
    return (.range lo hi,tail)
  | tail => some (x,tail)

def members : Nat → Reader (List Member)
  | _,']' :: tail => some ([],tail)
  | n+1,cs => do
    let (x,tail) ← part cs
    let (piece,tail) ← interval x tail
    let (rest,tail) ← members n tail
    return (piece :: rest,tail)
  | _,_ => none

def characterClass (cs : Chars) : Option (Class × Chars) := do
  let (negative,tail) := match cs with | '^' :: xs => (true,xs) | xs => (false,xs)
  let (parts,rest) ← members tail.length tail
  return (⟨parts,negative⟩,rest)

def atom (dotAll : Bool) : Reader Pattern
  | '[' :: tail => do
    let (c,tail) ← characterClass tail
    return (.one c,tail)
  | '.' :: tail => some (.one ⟨[.atom (.dot dotAll)],false⟩,tail)
  | c :: tail => do
    guard (!(bytes "^$.*+?()[]{}|").contains c)
    let (x,tail) ← part (c :: tail)
    return (.one ⟨[x],false⟩,tail)
  | [] => none

theorem descending (tail : Chars) :
    interval (.atom (.literal 122)) ('-' :: 'a' :: tail) = none := rfl

end JsProof.Test262.RegExpSyntax
