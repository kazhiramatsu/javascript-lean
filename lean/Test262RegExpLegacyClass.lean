import Test262RegExpLegacyEscape

/-! ECMA-262 (2025) B.1.2.1, B.1.2.4 and B.1.2.8.1.
Singleton endpoints use the usual interval. A class escape at either
end makes the hyphen a third member of the union. Descending singleton
endpoints are still rejected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacy
open RegExpSyntax (Chars Reader)
open Objects.RegExpCore (Member Class)

def part (named : Bool) : Reader Member
  | '\\' :: xs => character true named xs
  | ']' :: _ | [] => none
  | c :: xs => some (unit c.toNat,xs)

def single : Member → Option Nat
  | .atom (.literal n) => some n
  | _ => none

def combine (x y : Member) : Option (List Member) :=
  match single x,single y with
  | some a,some b => if a ≤ b then some [.range a b] else none
  | _,_ => some [x,y,unit 45]

theorem interval (ok : a ≤ b) : combine (unit a) (unit b) = some [.range a b] :=
  ite_eq_left ok

theorem descending (bad : b < a) : combine (unit a) (unit b) = none :=
  ite_eq_right (Nat.not_le_of_lt bad)

theorem union (set : single x = none ∨ single y = none) :
    combine x y = some [x,y,unit 45] := by
  cases set with
  | inl left => rw [combine,left]
  | inr right => rw [combine,right];cases single x <;> rfl

theorem union_accepts (x y : Member) (u : Nat) :
    Class.accepts ⟨[x,y,unit 45],false⟩ false u =
    (x.accepts u || (y.accepts u || (unit 45).accepts u)) := by
  change ((x.accepts u || false) || ((y.accepts u || false) ||
    (((unit 45).accepts u || false) || false))) = _
  rw [Bool.or_false,Bool.or_false,Bool.or_false,Bool.or_false]

def span (named : Bool) (x : Member) : Reader (List Member)
  | '-' :: ']' :: xs => some ([x,unit 45],']' :: xs)
  | '-' :: xs => do
    let (y,tail) ← part named xs
    return (← combine x y,tail)
  | tail => some ([x],tail)

def members (named : Bool) : Nat → Reader (List Member)
  | _,']' :: xs => some ([],xs)
  | k+1,xs => do
    let (x,tail) ← part named xs
    let (ys,tail) ← span named x tail
    let (more,tail) ← members named k tail
    return (ys ++ more,tail)
  | 0,_ => none

def bracket (named : Bool) (cs : Chars) : Option (Class × Chars) := do
  let (negative,xs) := match cs with | '^' :: body => (true,body) | _ => (false,cs)
  let (ps,tail) ← members named xs.length xs
  return (⟨ps,negative⟩,tail)

end JsProof.Test262.RegExpLegacy
