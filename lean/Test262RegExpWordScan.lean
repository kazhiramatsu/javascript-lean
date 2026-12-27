import Test262DataViewNumericScan

/-! Slash at the start of an operand recognizes exactly one word escape
or dot, optionally followed by a contiguous g. The scanner never treats
quoted contents as pattern tokens and never splits off a flag suffix. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWordScan

def finish (name : String) (width : Nat) :
    List Char → Option (Lex.Kind × Nat × List Char)
  | 'g' :: tail => if tail.head?.any idPart then none else some (.word (name ++ "g"),width+1,tail)
  | tail => if tail.head?.any idPart then none else some (.word name,width,tail)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '/', '\\' :: 'w' :: '/' :: rest => finish "/\\w/" 4 rest
  | '/', '.' :: '/' :: rest => finish "/./" 3 rest
  | _,_ => DataViewNumericScan.atom line c cs

theorem global_word (line : Bool) (xs : List Char) (suffix : xs.head?.any idPart = false) :
    atom line '/' ('\\' :: 'w' :: '/' :: 'g' :: xs) = some (.word "/\\w/g",5,xs) := by
  rw [atom,finish,suffix];rfl

theorem second_flag (line : Bool) (xs : List Char) (ok : idPart c = true) :
    atom line '/' ('\\' :: 'w' :: '/' :: 'g' :: c :: xs) = none := by
  change (if idPart c then none else some _) = _
  rw [ite_eq_left ok]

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

end JsProof.Test262.RegExpWordScan

