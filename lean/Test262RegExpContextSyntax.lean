import ObjectRegExpContextLaws
import Test262RegExpLiteral

/-! Context-dependent pattern terms. Group numbering increases on
entry. Only decimal backreferences within the total group count are
accepted, including forward references. Outside classes a word
assertion and a lookahead are not quantifiable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpContext.Syntax
open Objects.RegExpContext (Term Mark Modes)
open RegExpSyntax (Reader Chars natural limits)

def modes (cs : Chars) : Modes := ⟨cs.contains 'i',cs.contains 'm',cs.contains 's'⟩

def flags (allowed : Chars) : Chars → Bool
  | [] => true
  | c :: cs => allowed.contains c && !cs.contains c && flags allowed cs

def localFlag (c : Char) := c == 'i' || c == 'm' || c == 's'

def edits (xs : Chars) : Option (Modes × Modes × Chars) := do
  let positive := xs.takeWhile localFlag
  let tail := xs.dropWhile localFlag
  let (negative,tail) ← match tail with
    | '-' :: rest => do
      let off := rest.takeWhile localFlag
      guard (!positive.isEmpty || !off.isEmpty)
      some (off,rest.dropWhile localFlag)
    | _ => some ([],tail)
  let ':' :: rest := tail | none
  guard (flags (bytes "ims") (positive ++ negative))
  return (modes positive,modes negative,rest)

inductive Group where
  | capture (i : Nat)
  | modify (add remove : Modes)
  | peek (yes : Bool)

def group (n : Nat) : Chars → Option (Group × Nat × Chars)
  | '?' :: '=' :: xs => some (.peek true,n,xs)
  | '?' :: '!' :: xs => some (.peek false,n,xs)
  | '?' :: xs => do
    let (add,remove,tail) ← edits xs
    return (.modify add remove,n,tail)
  | xs => some (.capture (n+1),n+1,xs)

def quantified (q : Term) (lo : Nat) (hi : Option Nat) : Chars → Term × Chars
  | '?' :: xs => (.times lo hi false q,xs)
  | xs => (.times lo hi true q,xs)

def quantify (q : Term) : Reader Term
  | '?' :: xs => some (quantified q 0 (some 1) xs)
  | '*' :: xs => some (quantified q 0 none xs)
  | '+' :: xs => some (quantified q 1 none xs)
  | '{' :: xs => do
    let ((lo,hi),tail) ← limits xs
    return quantified q lo hi tail
  | xs => some (q,xs)

def Group.wrap (g : Group) (q : Term) (xs : Chars) : Option (Term × Chars) :=
  match g with
  | .capture i => quantify (.group i q) xs
  | .modify add remove => quantify (.modify add remove q) xs
  | .peek yes => some (.ahead yes q,xs)

def literal (c : Nat) : Term := .basic (.one ⟨[.atom (.literal c)],false⟩)

def escape : Reader Term
  | '0' :: xs => do
    guard (!xs.head?.any digit)
    return (literal 0,xs)
  | 'x' :: a :: b :: xs => do
    let ([c],3) ← Values.Text.chunk '\\' ['x',a,b] | none
    return (literal c,xs)
  | 'u' :: a :: b :: c :: d :: xs => do
    guard (a ≠ '{')
    let ([u],5) ← Values.Text.chunk '\\' ['u',a,b,c,d] | none
    return (literal u,xs)
  | 'c' :: c :: xs => do
    guard (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))
    return (literal (c.toNat % 32),xs)
  | c :: xs => do
    if digit c then
      let (i,tail) ← natural (c :: xs)
      return (.back i,tail)
    return (.basic (.one ⟨[← RegExpSyntax.escaped c],false⟩),xs)
  | [] => none

def atom : Reader Term
  | '.' :: xs => some (.dot,xs)
  | '\\' :: xs => escape xs
  | xs => do
    let (p,tail) ← RegExpSyntax.atom false xs
    return (.basic p,tail)

def join (p q : Term) : Term := match p with
  | .basic .empty => q
  | _ => .seq p q

theorem duplicate (member : xs.contains c = true) :
    flags allowed (c :: xs) = false := by
  rw [flags,member];simp only [Bool.not_true,Bool.and_false,Bool.false_and]

theorem peek_not_repeated (q : Term) (yes : Bool) (xs : Chars) :
    (Group.peek yes).wrap q xs = some (.ahead yes q,xs) := rfl

end JsProof.Test262.RegExpContext.Syntax
