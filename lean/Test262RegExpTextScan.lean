import Test262RegExpSetScan

/-! Separate literal and JS string tokens. The restricted readers
using this scanner have no division expressions. Preserve the line
restriction on return and arrow parameters across comments and the
two-piece replay split. Templates here have exactly two substitutions
with simple identifiers and unescaped printable ASCII fragments. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextScan
open Values (Text)
open RegExpNameScan (Chars)
open StringLiteralScan (compatible)

structure Template where
  left : Text
  first : String
  middle : Text
  second : String
  right : Text
  deriving Lean.ToExpr

inductive Token where
  | basic (k : Lex.Kind)
  | literal (s f : Text)
  | template (t : Template)
  deriving Lean.ToExpr

abbrev Tokens := List Token
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def fragment (cs : Chars) : Text × Chars :=
  let plain := fun c : Char => decide (32 ≤ c.toNat ∧ c.toNat < 127 ∧
    c ≠ '\\' ∧ c ≠ '$' ∧ c ≠ '`')
  ((cs.takeWhile plain).map Char.toNat,cs.dropWhile plain)

def part (cs : Chars) : Option (Text × String × Chars) := do
  let (s,'$' :: '{' :: xs) := fragment cs | none
  let (name,'}' :: tail) := ArrayScan.ident xs | none
  let k := String.ofList name
  guard (identifier k)
  return (s,k,tail)

def template (cs : Chars) : Option (Token × Chars) := do
  let (l,x,xs) ← part cs
  let (m,y,ys) ← part xs
  let (r,'`' :: tail) := fragment ys | none
  return (.template ⟨l,x,m,y,r⟩,tail)

def atom (line : Bool) : Char → Chars → Option (Token × Chars)
  | '/',cs => do
    let (.literal s f,rest) ← RegExpSetScan.pattern false [] cs | none
    return (.literal s f,rest)
  | '`',cs => template cs
  | c,cs => do
    let (kind,_,rest) ← DataViewNumericScan.atom line c cs
    return (.basic kind,rest)

def restricted : Tokens → Bool
  | .basic (.word "return") :: _ => true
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
    if restricted a.reverse && !b.isEmpty then reject "syntax" "newline after return"
    else .ok (a ++ b)
  | _,_ => reject "syntax" "unsupported RegExp text token"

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

theorem no_split_return (a : Tokens) (token : Token) (b : Tokens)
    (last : restricted a.reverse = true) :
    combine (some a) (some (token :: b)) = reject "syntax" "newline after return" := by
  rw [combine,last];rfl

end JsProof.Test262.RegExpTextScan
