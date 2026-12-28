import Test262RegExpInvalidControlSchedule
import Test262RegExpSetScan

/-! Distinguish a regexp literal from a quoted pattern string.
The only template substitutions admitted by this reader are reads
of the two in-scope primitive string bindings. No call or arbitrary
expression can disappear inside an assertion message. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpInvalidControlScan
open StringLiteralScan (compatible)

def diagnostic (width : Nat) : List Char → Option (Lex.Kind × Nat × List Char)
  | [] => none
  | '`' :: cs => some (.word "`",width+1,cs)
  | '\\' :: '\\' :: cs => diagnostic (width+2) cs
  | '$' :: '{' :: 'l' :: 'e' :: 't' :: 't' :: 'e' :: 'r' :: '}' :: cs
  | '$' :: '{' :: 's' :: 'o' :: 'u' :: 'r' :: 'c' :: 'e' :: '}' :: cs =>
    diagnostic (width+9) cs
  | '$' :: _ | '\\' :: _ => none
  | c :: cs =>
    if 32 ≤ c.toNat ∧ c.toNat < 127 then diagnostic (width+1) cs else none

def pattern (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let (.literal body [],rest) ← RegExpSetScan.pattern false [] cs | none
  guard (body.all fun n => n < 128)
  let token := String.ofList ('/' :: body.map Char.ofNat)
  guard ((bytes token).map Char.toNat = 47 :: body)
  return (.word token,body.length+2,rest)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c with
  | '`' => diagnostic 1 cs
  | '/' => pattern cs
  | '*' => some (.word "*",1,cs)
  | '>' => some (.word ">",1,cs)
  | _ => RegExpGuardScan.atom line c cs

theorem closed (cs : List Char) :
    diagnostic 1 ('$' :: '{' :: 'x' :: '}' :: cs) = none ∧
    diagnostic 1 ('$' :: '{' :: 'l' :: 'e' :: 't' :: 't' :: 'e' :: 'r' :: '(' :: cs) = none ∧
    diagnostic 1 ('\n' :: cs) = none := ⟨rfl,rfl,rfl⟩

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

end JsProof.Test262.RegExpInvalidControlScan
