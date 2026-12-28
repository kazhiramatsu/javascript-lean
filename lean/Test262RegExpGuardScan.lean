import Test262RegExpUnicodeScan

/-! Adjacent logical OR for the short-circuit match-array guard.
Quoted text, comments, regular expression tokens and restricted
postfix or throw boundaries retain the previous scanning rules.
A percent token is available for code-unit arithmetic in these guards. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuardScan
open StringLiteralScan (compatible)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '|','|' :: tail => some (.word "||",2,tail)
  | '%',tail => some (.word "%",1,tail)
  | _,_ => RegExpScan.atom line c cs

theorem punctuation (line : Bool) (xs : List Char) :
    atom line '|' ('|' :: xs) = some (.word "||",2,xs) ∧
    atom line '&' ('&' :: xs) = some (.logical .andOp,2,xs) ∧
    atom line '%' xs = some (.word "%",1,xs) ∧
    identifier "||" = false ∧ identifier "%" = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem adjacent (line : Bool) (xs : List Char) :
    atom line '|' (' ' :: '|' :: xs) = none ∧
    atom line '!' ('=' :: '=' :: xs) = some (.word "!==",3,xs) ∧
    atom line '=' ('=' :: '=' :: xs) = some (.equal true false,3,xs) :=
  ⟨rfl,rfl,rfl⟩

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

end JsProof.Test262.RegExpGuardScan
