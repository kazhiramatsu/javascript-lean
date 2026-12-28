import Test262RegExpTextScan

/-! Raw non-ASCII literals, strict inequality and ASI after throw.
Quote decoding stays separate from byte-level regular expressions.
The closed grammar admits no use of the division operator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLiteralRenderingScan
open RegExpNameScan (Chars)
open StringLiteralScan (compatible)
open RegExpTextScan (Token)
abbrev Tokens := RegExpTextScan.Tokens

def atom (line : Bool) : Char → Chars → Option (Token × Chars)
  | '!','=' :: '=' :: xs => some (.basic (.word "!=="),xs)
  | c,xs => RegExpTextScan.atom line c xs

def restricted : Tokens → Bool
  | .basic (.word "throw") :: _ => true
  | _ => false

def scan (line : Bool) (rev : Tokens) : Nat → Chars → Option Tokens
  | _,[] => some rev.reverse
  | 0,_ => none
  | n+1,'/' :: '/' :: cs => scan line rev n (ArrayLines.comment 0 cs).2
  | n+1,'/' :: '*' :: cs => do
    let (_,inside,tail) ← ArrayBlocks.block cs
    scan (line || inside) rev n tail
  | n+1,c :: cs => do
    if whitespace c then return ← scan (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && restricted rev))
    let (token,rest) ← atom line c cs
    scan false (token :: rev) n rest

theorem no_arrow (cs : Chars) : atom true '=' ('>' :: cs) = none := rfl

def initial (n : Nat) (s : String) : Option Tokens := do
  let cs := bytes s
  guard (compatible cs)
  scan false [] n cs

def continuation (_offset fuel : Nat) (s : String) : Option Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (compatible cs)
    scan true [] fuel (c :: cs)

theorem checked_prefix (ok : initial n s = some ts) : compatible (bytes s) = true := by
  cases h : compatible (bytes s) with
  | true => rfl
  | false => dsimp only [initial] at ok;rw [h] at ok;cases ok

def first (a : String) := initial a.utf8ByteSize a
def second (a b : String) := continuation a.utf8ByteSize b.utf8ByteSize b

theorem first_width {a : String} {m : Nat} {ts : Option Tokens}
    (size : a.utf8ByteSize = m) (left : initial m a = ts) : first a = ts := by
  rw [first,size,left]

theorem second_offset {a b : String} {m n : Nat} {ts : Option Tokens}
    (size : a.utf8ByteSize = m) (width : b.utf8ByteSize = n)
    (right : continuation m n b = ts) : second a b = ts := by
  rw [second,size,width,right]

def combine : Option Tokens → Option Tokens → Result Tokens
  | some a,some b =>
    if restricted a.reverse && !b.isEmpty then reject "syntax" "newline after throw"
    else .ok (a ++ b)
  | _,_ => reject "syntax" "unsupported literal source token"

def lexCut (a b s : String) : Result Tokens :=
  if s = a ++ b then combine (first a) (second a b)
  else reject "syntax" "mismatched source pieces"

def lexAll (s : String) : Result Tokens :=
  let (a,b) := ArrayScan.chunks s
  lexCut a b s

theorem lex_stages {s a b : String} {x y : Option Tokens} {ts : Tokens}
    (cutAt : s = a ++ b) (left : first a = x) (right : second a b = y)
    (joined : combine x y = .ok ts) :
    lexCut a b s = .ok ts := by rw [lexCut,ite_eq_left cutAt,left,right,joined]

theorem no_split_throw (a : Tokens) (token : Token) (b : Tokens)
    (last : restricted a.reverse = true) :
    combine (some a) (some (token :: b)) = reject "syntax" "newline after throw" := by
  rw [combine,last];rfl

end JsProof.Test262.RegExpLiteralRenderingScan
