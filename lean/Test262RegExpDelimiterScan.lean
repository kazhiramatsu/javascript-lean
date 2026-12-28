import Test262RegExpUnicodeScan
import Test262RegExpClasses

/-! ECMA-262 (2025) §12.9.5. Backslash sequences and characters
inside a class cannot terminate a literal. This scanner keeps the
original bytes for the separate Pattern grammar. It is used only
by Script readers which admit no division expressions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDelimiterScan
open StringLiteralScan (compatible)
open RegExpSyntax (Chars)
open Objects.Assign (bind_some_iff)

def printable (c : Char) := 32 ≤ c.toNat && c.toNat < 127

def advance (inside : Bool) (c : Char) :=
  if inside then c != ']' else c == '['

def body : Nat → Bool → Chars → Option (Chars × Chars)
  | 0,_,_ | _,_,[] => none
  | n+1,inside,c :: cs =>
    if c = '\\' then
      match cs with
      | [] => none
      | d :: rest => if printable d then do
          let (part,tail) ← body n inside rest
          return (c :: d :: part,tail)
        else none
    else if c = '/' ∧ inside = false then some ([],cs)
    else if printable c then do
      let (part,tail) ← body n (advance inside c) cs
      return (c :: part,tail)
    else none

variable {xs p rest : Chars}

theorem separated (ok : body n inside xs = some (p,rest)) :
    xs = p ++ '/' :: rest := by
  induction n generalizing xs p inside with
  | zero => cases ok
  | succ n ih =>
    cases xs with
    | nil => cases ok
    | cons c cs =>
      rw [body.eq_def] at ok
      dsimp only at ok
      split at ok
      next =>
        cases cs with
        | nil => cases ok
        | cons d ds =>
          dsimp only at ok
          split at ok
          next =>
            obtain ⟨⟨q,tail⟩,head,done⟩ := bind_some_iff.mp ok
            cases done
            rw [ih head];rfl
          next => cases ok
      next =>
        split at ok
        next close => cases ok;rw [close.1];rfl
        next =>
          split at ok
          next =>
            obtain ⟨⟨q,tail⟩,head,done⟩ := bind_some_iff.mp ok
            cases done
            rw [ih head];rfl
          next => cases ok

def splitBody (cs : Chars) := do
  let (p,rest) ← body 513 false cs
  guard (!p.isEmpty && p.head? != some '*')
  return (p,rest)

theorem exact_split (ok : splitBody xs = some (p,rest)) : xs = p ++ '/' :: rest := by
  obtain ⟨⟨q,tail⟩,head,done⟩ := bind_some_iff.mp ok
  obtain ⟨_,_,done⟩ := bind_some_iff.mp done
  cases done
  exact separated head

def token (cs : Chars) : Option (Lex.Kind × Nat × Chars) := do
  let (p,rest) ← splitBody cs
  let (suffix,tail) := ArrayScan.ident rest
  let word := '/' :: p ++ '/' :: suffix
  return (.word (String.ofList word),word.length,tail)

def atom (line : Bool) (c : Char) (cs : Chars) : Option (Lex.Kind × Nat × Chars) :=
  if c = '/' then token cs else RegExpScan.atom line c cs

theorem protected_slash :
    splitBody ['\\','/','/','g'] = some (['\\','/'],['g']) ∧
    splitBody ['[','/',']','/'] = some (['[','/',']'],[]) ∧
    splitBody ['[','\\',']','/'] = none := ⟨rfl,rfl,rfl⟩

theorem newline (cs : Chars) (n : Nat) (inside : Bool) :
    body (n+1) inside ('\n' :: cs) = none ∧
    body (n+1) inside ('\\' :: '\r' :: cs) = none := ⟨rfl,rfl⟩

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def initial (n : Nat) (s : String) : Option Lex.Tokens := do
  let cs := bytes s
  guard (compatible cs)
  scan 0 false [] n cs

def continuation (offset fuel : Nat) (s : String) : Option Lex.Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (compatible cs)
    scan offset false [] fuel (c :: cs)

theorem checked_prefix (ok : initial n s = some ts) : compatible (bytes s) = true := by
  cases h : compatible (bytes s) with
  | true => rfl
  | false => dsimp only [initial] at ok;rw [h] at ok;cases ok

def first (a : String) := initial a.utf8ByteSize a
def second (a b : String) := continuation a.utf8ByteSize b.utf8ByteSize b

theorem first_width {a : String} {m : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (left : initial m a = ts) : first a = ts := by
  rw [first,size,left]

theorem second_offset {a b : String} {m n : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (width : b.utf8ByteSize = n)
    (right : continuation m n b = ts) : second a b = ts := by
  rw [second,size,width,right]

abbrev combine := DataViewNumericScan.combine

def lexCut (a b s : String) : Result Lex.Tokens :=
  if s = a ++ b then combine (first a) (second a b)
  else reject "syntax" "mismatched source pieces"

def lexAll (s : String) : Result Lex.Tokens :=
  let (a,b) := ArrayScan.chunks s
  lexCut a b s

theorem lex_stages {s a b : String} {x y : Option Lex.Tokens} {ts : Lex.Tokens}
    (cutAt : s = a ++ b) (left : first a = x) (right : second a b = y)
    (joined : combine x y = .ok ts) :
    lexCut a b s = .ok ts := by rw [lexCut,ite_eq_left cutAt,left,right,joined]

end JsProof.Test262.RegExpDelimiterScan
