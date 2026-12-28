import ObjectRegExpUnicode
import Test262RegExpParts

/-! ECMA-262 (2025) §22.2.1. A regular expression literal carries
the exact source and flags. The Unicode grammar here accepts ordinary
patterns without classes or escapes, and a separate alternative consisting
of fixed-width Unicode escapes, optionally following a start anchor. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeLiteral
open Values (Text)
open Objects
open RegExpCore (Pattern)
open RegExpSyntax (Chars)
open RegExpParts (Literal)

def flags : Chars → Bool
  | [] => true
  | c :: cs => (bytes "gysuv").contains c && !cs.contains c && flags cs

def full (fs : Chars) := fs.contains 'u' || fs.contains 'v'

def escapes : Chars → Option Text
  | [] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: tail => do
    guard (a ≠ '{')
    let ([u],5) ← Text.chunk '\\' ['u',a,b,c,d] | none
    return u :: (← escapes tail)
  | _ => none

def sequence : List Nat → Pattern
  | [] => .empty
  | u :: rest => .seq (.one ⟨[.atom (.literal u)],false⟩) (sequence rest)

def atoms (unicode : Bool) (xs : Chars) : Option Pattern := do
  guard (!xs.isEmpty)
  let units ← escapes xs
  let cps := if unicode then RegExpUnicode.points (Strings.Iteration.split units) else units
  return sequence cps

def parseEscapes (unicode : Bool) : Chars → Option Pattern
  | '^' :: '|' :: xs => do return .alt (.position false) (← atoms unicode xs)
  | xs => atoms unicode xs

def pattern (fs body : Chars) : Option (Pattern × Nat) := do
  if body.contains '\\' then return (← parseEscapes (full fs) body,0)
  guard (!body.contains '[')
  let (p,n,[]) ← RegExpSyntax.expression (fs.contains 's') body.length .empty 0 body | none
  guard (n = p.slots.length)
  return (p,n)

def read (unicode : Bool) (name : String) : Option Literal := do
  let '/' :: xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/' :: fs := xs.dropWhile (fun c => c != '/') | none
  guard (flags fs && !(fs.contains 'u' && fs.contains 'v') && full fs == unicode)
  guard (!body.isEmpty && body.length ≤ 512 && body.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  let (p,n) ← pattern fs body
  let code : RegExpCore.Code := ⟨p,n,fs.contains 'g',fs.contains 'y',false⟩
  return ⟨body.map Char.toNat,⟨code,fs.map Char.toNat⟩⟩

theorem mode (ok : read unicode name = some p) :
    ∃ fs, flags fs = true ∧ (fs.contains 'u' && fs.contains 'v') = false ∧
      full fs = unicode ∧ p.parsed.flags = fs.map Char.toNat ∧ p.parsed.code.fold = false := by
  unfold read at ok
  split at ok
  next =>
    dsimp only at ok
    split at ok
    next fs _ =>
      obtain ⟨_,valid,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨p,n⟩,_,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      unfold guard at valid
      split at valid
      next h =>
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨f,e⟩ := Bool.and_eq_true_iff.mp a
        have haveInv : ∀ a : Bool, (!a) = true → a = false := by intro a;cases a <;> intro eq <;> cases eq <;> rfl
        exact ⟨fs,f,haveInv _ e,eq_of_beq b,rfl,rfl⟩
      next => cases valid
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpUnicodeLiteral
