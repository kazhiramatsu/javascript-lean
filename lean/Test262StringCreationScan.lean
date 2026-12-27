import Test262DataViewNumericScan
import ObjectAssign

/-! A fractional literal without an initial digit is equivalent to
the same literal with a leading zero. Keep its original source width.
Slash is reserved for a division after the left numeric operand.
The comment branches run first. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCreationScan

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/',_ => some (.word "/",1,cs)
  | '.',d :: _ =>
    if digit d then do
      let (.fraction coeff exponent,width+1,tail) ←
        DataViewNumericScan.extended '0' ('.' :: cs) | none
      return (.fraction coeff exponent,width,tail)
    else DataViewNumericScan.atom line c cs
  | _,_ => DataViewNumericScan.atom line c cs

theorem leading_point {d : Char} (ok : digit d = true)
    (token : atom line '.' (d :: cs) = some (k,n,tail)) :
    DataViewNumericScan.extended '0' ('.' :: d :: cs) = some (k,n+1,tail) := by
  rw [atom,ite_eq_left ok] at token
  obtain ⟨⟨kind,w,t⟩,read,rest⟩ := Objects.Assign.bind_some_iff.mp token
  cases kind <;> cases w <;> cases rest
  exact read

theorem division (line : Bool) (cs : List Char) :
    atom line '/' cs = some (.word "/",1,cs) ∧ identifier "/" = false := ⟨rfl,rfl⟩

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

end JsProof.Test262.StringCreationScan
