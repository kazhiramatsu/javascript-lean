import Test262RegExpUnicodeScan

/-! A delimited template token distinct from an ordinary quoted
string. All dollars and backslashes reach the receiving parser.
Only doubled backslashes enter this single-line grammar. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpEscapeLoopScan
open StringLiteralScan (compatible)

def template : List Char → Option (Values.Text × List Char)
  | [] => none
  | '`' :: tail => some ([],tail)
  | '\\' :: '\\' :: cs => do
    let (s,tail) ← template cs
    return (92 :: 92 :: s,tail)
  | '\\' :: _ => none
  | c :: cs => do
    guard (32 ≤ c.toNat ∧ c.toNat < 127)
    let (s,tail) ← template cs
    return (c.toNat :: s,tail)

theorem literal (tail : List Char) :
    template ('\\' :: '\\' :: '`' :: tail) = some ([92,92],tail) ∧
    template ('\\' :: '`' :: tail) = none ∧ template ('\n' :: tail) = none ∧
    identifier "`" = false := ⟨rfl,rfl,rfl,rfl⟩

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, '`' :: cs => do
    guard (!(line && ArrayScan.restricted rev))
    let (body,tail) ← template cs
    scan (pos+body.length+2) false
      (⟨.text body,pos+1,false⟩ :: ⟨.word "`",pos,line⟩ :: rev) n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← RegExpScan.atom line c cs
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

end JsProof.Test262.RegExpEscapeLoopScan
