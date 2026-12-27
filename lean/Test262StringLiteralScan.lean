import Test262DataViewNumericScan

/-! The shared byte scanner already dispatches quoted non-ASCII
literals to Text.quoted. Its comment scanning counts only CR and LF.
Exclude raw LS and PS throughout either chunk to avoid losing a line
terminator in a comment. Both remain available through escapes. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringLiteralScan

def compatible : List Char → Bool
  | [] => true
  | '\xE2' :: '\x80' :: '\xA8' :: _
  | '\xE2' :: '\x80' :: '\xA9' :: _ => false
  | _ :: tail => compatible tail

def initial (n : Nat) (s : String) : Option Lex.Tokens := do
  let cs := bytes s
  guard (compatible cs)
  DataViewNumericScan.scan 0 false [] n cs

def continuation (offset fuel : Nat) (s : String) : Option Lex.Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (compatible cs)
    DataViewNumericScan.scan offset false [] fuel (c :: cs)

theorem refuses_break (tail : List Char) :
    compatible ('\xE2' :: '\x80' :: '\xA8' :: tail) = false ∧
    compatible ('\xE2' :: '\x80' :: '\xA9' :: tail) = false := ⟨rfl,rfl⟩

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

end JsProof.Test262.StringLiteralScan
