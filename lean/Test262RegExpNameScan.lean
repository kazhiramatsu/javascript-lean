import Test262RegExpNameRaw

/-! Scan a restricted Script with RegExp literals. No character
classes, line terminators or escaped slashes in a literal. An escape
and its next byte are consumed together. No token crosses a replay
cut and this grammar contains no line-restricted production. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameScan
open StringLiteralScan (compatible)

def allowed (c : Char) := decide (32 ≤ c.toNat ∧ c ≠ '/' ∧ c ≠ '[' ∧ c ≠ ']')

def pattern (rev : Chars) : Chars → Option (Kind × Chars)
  | [] => none
  | '/' :: rest => do
    let (fs,tail) := ArrayScan.ident rest
    guard (!rev.isEmpty && !tail.head?.any extended)
    return (.literal (← utf16 rev.reverse) (fs.map Char.toNat),tail)
  | '\\' :: c :: tail => if allowed c then pattern (c :: '\\' :: rev) tail else none
  | c :: tail => if allowed c then pattern (c :: rev) tail else none

theorem newline (rev tail : Chars) : pattern rev ('\n' :: tail) = none ∧
    pattern rev ('\\' :: '\r' :: tail) = none := ⟨rfl,rfl⟩

def scan (rev : Tokens) : Nat → Chars → Option Tokens
  | _,[] => some rev.reverse
  | 0,_ => none
  | n+1,'/' :: '/' :: cs => scan rev n (ArrayLines.comment 0 cs).2
  | n+1,'/' :: '*' :: cs => do
    let (_,_,tail) ← ArrayBlocks.block cs
    scan rev n tail
  | n+1,'/' :: cs => do
    let (part,tail) ← pattern [] cs
    scan (part :: rev) n tail
  | n+1,c :: cs => do
    if whitespace c then return ← scan rev n cs
    let (part,tail) ← atom c cs
    scan (part :: rev) n tail

def initial (n : Nat) (s : String) : Option Tokens := do
  let cs := bytes s
  guard (compatible cs)
  scan [] n cs

def continuation (_offset fuel : Nat) (s : String) : Option Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (compatible cs)
    scan [] fuel (c :: cs)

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
  | some a,some b => .ok (a ++ b)
  | _,_ => reject "syntax" "unsupported RegExp name token"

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

end JsProof.Test262.RegExpNameScan
