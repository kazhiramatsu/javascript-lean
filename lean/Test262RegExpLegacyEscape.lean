import Test262RegExpContext

/-! ECMA-262 (2025) B.1.2. Non-Unicode pattern escapes use ordered
alternatives. A full decimal reference has priority over a shorter
legacy octal or identity escape. Brackets disable backreferences. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacy
open RegExpSyntax (Reader Chars)
open Objects.RegExpCore (Member)
open Objects.RegExpContext (Term)

def unit (c : Nat) : Member := .atom (.literal c)
def octet (c : Char) := decide ('0' ≤ c ∧ c ≤ '7')
def value (c : Char) := c.toNat - 48

def extend : Nat → Nat → Chars → Nat × Chars
  | k+1,n,c :: xs =>
    if octet c then extend k (n*8 + value c) xs else (n,c::xs)
  | _,n,xs => (n,xs)

def octal (c : Char) (xs : Chars) :=
  extend (if value c < 4 then 2 else 1) (value c) xs

theorem octal_high (high : 4 ≤ value a) (digitB : octet b = true) (xs : Chars) :
    octal a (b::xs) = (value a*8 + value b,xs) := by
  rw [octal,ite_eq_right (Nat.not_lt_of_le high),extend,digitB];rfl

theorem octal_low (low : value a < 4) (digitB : octet b = true) (digitC : octet c = true)
    (xs : Chars) :
    octal a (b::c::xs) = ((value a*8 + value b)*8 + value c,xs) := by
  rw [octal,ite_eq_left low,extend,digitB,ite_eq_left rfl,extend,digitC];rfl

def control (inside : Bool) (c : Char) :=
  decide ('A' ≤ c ∧ c ≤ 'Z' ∨ 'a' ≤ c ∧ c ≤ 'z') ||
    (inside && (digit c || c == '_'))

def ctrl (inside : Bool) : Chars → Member × Chars
  | [] => (unit 92,['c'])
  | c::xs => if control inside c then (unit (c.toNat % 32),xs)
             else (unit 92,'c'::c::xs)

theorem fallback (bad : control inside c = false) (xs : Chars) :
    ctrl inside (c :: xs) = (unit 92,'c' :: c :: xs) := by rw [ctrl,bad];rfl

theorem wrapped (yes : control inside c = true) (xs : Chars) :
    ctrl inside (c :: xs) = (unit (c.toNat % 32),xs) := by rw [ctrl,yes];rfl

def hex : Reader Nat
  | 'x' :: a :: b :: tail => do
    let ([n],3) ← Values.Text.chunk '\\' ['x',a,b] | none
    return (n,tail)
  | 'u' :: a :: b :: c :: d :: tail => do
    guard (a ≠ '{')
    let ([n],5) ← Values.Text.chunk '\\' ['u',a,b,c,d] | none
    return (n,tail)
  | _ => none

def character (inside named : Bool) : Reader Member
  | [] => none
  | 'c' :: xs => some (ctrl inside xs)
  | c :: xs => do
    if inside && c == 'b' then return (unit 8,xs)
    guard (!(named && c == 'k'))
    if octet c then
      let (n,ys) := octal c xs
      return (unit n,ys)
    if let some (n,ys) := hex (c::xs) then return (unit n,ys)
    return ((RegExpSyntax.escaped c).getD (unit c.toNat),xs)

def decimal (cs : Chars) :=
  (cs.takeWhile digit).foldl (fun n c => n*10 + value c) 0

def asReference (count : Nat) : Chars → Bool
  | [] => false
  | c::xs => digit c && c != '0' && decide (decimal (c::xs) ≤ count)

def escape (count : Nat) (named : Bool) (cs : Chars) : Option (Term × Chars) :=
  if asReference count cs then some (.back (decimal cs),cs.dropWhile digit)
  else do
    let (part,tail) ← character false named cs
    return (.basic (.one ⟨[part],false⟩),tail)

theorem precedence (hit : asReference count cs = true) (named : Bool) :
    escape count named cs = some (.back (decimal cs),cs.dropWhile digit) ∧
      decimal cs ≤ count := by
  refine ⟨ite_eq_left hit,?_⟩
  cases cs with
  | nil => cases hit
  | cons => exact of_decide_eq_true (Bool.and_eq_true_iff.mp hit).2

theorem unavailable (miss : count < decimal cs) :
    asReference count cs = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact Nat.not_lt_of_le (precedence yes false).2 miss

end JsProof.Test262.RegExpLegacy
