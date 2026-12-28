import Test262RegExpNameScan

/-! Lex a single-level class without interpreting its patterns.
A slash within brackets is an ordinary class character. A backslash
protects the next non-line-terminator. Reject nested classes in this
reader. Decoding the raw bytes reuses the prior UTF-8 proof. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetScan
open StringLiteralScan (compatible)
open RegExpNameScan (Chars extended atom utf16)
abbrev Tokens := RegExpNameScan.Tokens

def pattern (inside : Bool) (rev : Chars) : Chars → Option (RegExpNameScan.Kind × Chars)
  | [] => none
  | '/' :: rest => do
    if inside then return ← pattern true ('/' :: rev) rest
    let (fs,tail) := ArrayScan.ident rest
    guard (!rev.isEmpty && !tail.head?.any extended)
    return (.literal (← utf16 rev.reverse) (fs.map Char.toNat),tail)
  | '[' :: tail => if inside then none else pattern true ('[' :: rev) tail
  | ']' :: tail => if inside then pattern false (']' :: rev) tail else none
  | '\\' :: c :: tail => if 32 ≤ c.toNat then pattern inside (c :: '\\' :: rev) tail else none
  | c :: tail => if 32 ≤ c.toNat then pattern inside (c :: rev) tail else none

theorem newline (b : Bool) (rev tail : Chars) :
    pattern b rev ('\n' :: tail) = none ∧
    pattern b rev ('\\' :: '\r' :: tail) = none := ⟨rfl,rfl⟩

theorem nested (rev tail : Chars) :
    pattern true rev ('[' :: tail) = none ∧ pattern false rev (']' :: tail) = none := ⟨rfl,rfl⟩

theorem slash :
    pattern false [] [ '[','/','/',']','/',';'] =
      some (.literal [91,47,47,93] [],[';']) := rfl

def scan (rev : Tokens) : Nat → Chars → Option Tokens
  | _,[] => some rev.reverse
  | 0,_ => none
  | n+1,'/' :: '/' :: cs => scan rev n (ArrayLines.comment 0 cs).2
  | n+1,'/' :: '*' :: cs => do
    let (_,_,tail) ← ArrayBlocks.block cs
    scan rev n tail
  | n+1,'/' :: cs => do
    let (part,tail) ← pattern false [] cs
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
  | _,_ => reject "syntax" "unsupported RegExp set token"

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

end JsProof.Test262.RegExpSetScan
