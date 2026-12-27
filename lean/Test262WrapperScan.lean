import Test262DataViewNumericScan

/-! ASCII single-substitution templates, multiplication and division
on top of the existing literal scanner. The closer carries exactly the adjacent identifier-like tail
of the template. Nested expressions, escapes and literal newlines in
template text are not admitted. The offset counts every source byte. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.WrapperScan

def opener := "`${"

def closing (cs : List Char) : Option (Lex.Kind × Nat × List Char) := do
  let (body,rest) := ArrayScan.ident cs
  let '`' :: tail := rest | none
  guard (!body.contains '$')
  return (.word (String.ofList ('}' :: body ++ ['`'])),body.length + 2,tail)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  match c,cs with
  | '`','$' :: '{' :: tail => some (.word opener,3,tail)
  | '}',_ =>
    match closing cs with
    | some result => some result
    | none => DataViewNumericScan.atom line c cs
  | '*',_ => some (.word "*",1,cs)
  | '/',_ => some (.word "/",1,cs)
  | _,_ => DataViewNumericScan.atom line c cs

theorem template (line : Bool) (rest : List Char) :
    atom line '`' ('$' :: '{' :: rest) = some (.word opener,3,rest) ∧
    atom line '}' ('`' :: rest) = some (.word "}`",2,rest) ∧
    atom line '}' ('a' :: 'b' :: '`' :: rest) = some (.word "}ab`",4,rest) :=
  ⟨rfl,rfl,rfl⟩

theorem distinct :
    identifier opener = false ∧ identifier "}`" = false ∧
    identifier "*" = false ∧ identifier "/" = false := ⟨rfl,rfl,rfl,rfl⟩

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
  | _,_ => reject "syntax" "unsupported wrapper token"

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

end JsProof.Test262.WrapperScan
