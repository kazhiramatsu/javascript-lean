import Test262DataViewRange

/-! The byte reader adds hexadecimal integers with an optional
immediately adjacent BigInt suffix, and delegates scientific decimal
notation to the same literal reader used by the existing source lexer.
The line restriction before an arrow and after return/throw is retained. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewNumericScan

private def nibble (c : Char) : Option Nat :=
  if digit c then some (c.toNat-48)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat-55)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat-87)
  else none

private def latin : List Char → Nat → Option (Lex.Kind × Nat)
  | [], n => some (.decimal n,0)
  | ['n'], n => some (.bigint (.ofNat n),1)
  | c :: rest,n => do
    let digit ← nibble c
    let (token,size) ← latin rest (16*n+digit)
    return (token,1+size)

private def exponentChars (c : Char) : Bool :=
  digit c || c == 'e' || c == 'E' || c == '.' || c == '-' || c == '+'

def extended (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  guard (digit c)
  if c = '0' then
    if let marker :: xs := cs then
      if marker = 'x' ∨ marker = 'X' then
        let (run,tail) := ArrayScan.ident xs
        let first :: later := run | none
        let n ← nibble first
        let (token,count) ← latin later n
        return (token,3+count,tail)
  let span := (c :: cs).takeWhile exponentChars
  let rest := (c :: cs).dropWhile exponentChars
  guard (!rest.head?.any idPart)
  let .ok [⟨.fraction coeff exp,0,false⟩] := Lex.lexAll (String.ofList span) | none
  return (.fraction coeff exp,span.length,rest)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match DataViewScan.atom line c cs with
  | some token => some token
  | none => extended c cs

theorem preserves {line : Bool} {c : Char} {cs : List Char}
    {token : Lex.Kind × Nat × List Char} (valid : DataViewScan.atom line c cs = some token) :
    atom line c cs = some token := by rw [atom,valid]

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
  guard (cs.all (fun c => c.toNat < 128))
  scan 0 false [] n cs

def continuation (offset fuel : Nat) (s : String) : Option Lex.Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs => do
    guard (c = '\n' ∨ c = '\r')
    guard (cs.all (fun d => d.toNat < 128))
    scan offset false [] fuel (c :: cs)

def first (a : String) := initial a.utf8ByteSize a
def second (a b : String) := continuation a.utf8ByteSize b.utf8ByteSize b

theorem first_width {a : String} {m : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (left : initial m a = ts) : first a = ts := by
  rw [first,size,left]

theorem second_offset {a b : String} {m n : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (width : b.utf8ByteSize = n)
    (right : continuation m n b = ts) : second a b = ts := by
  rw [second,size,width,right]

def combine : Option Lex.Tokens → Option Lex.Tokens → Result Lex.Tokens
  | some a,some b =>
    if ArrayScan.restricted a.reverse && !b.isEmpty then reject "syntax" "line terminator"
    else .ok (a ++ b)
  | _,_ => reject "syntax" "unsupported DataView token"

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

end JsProof.Test262.DataViewNumericScan
