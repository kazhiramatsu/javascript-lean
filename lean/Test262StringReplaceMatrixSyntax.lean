import Test262StringReplaceMatrixChecked

/-! Recognize complete LF-delimited productions. String operands are
decoded by the shared ECMAScript literal scanner. Bare source bytes
are printable ASCII, tabs or two-byte UTF-8 Greek letters. No line
terminator can hide inside a comment or change a return statement. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.StringReplaceMatrix
open Objects
open Values (Text Number)
open LiteralCallback (Body Piece)
open LiteralMatrix (Row Loop Query data)
open LiteralProtocol (Home Own text)

abbrev Chars := List Char
abbrev Reader (α : Type) := Chars → Option (α × Chars)

def left (cs : Chars) := cs.dropWhile (fun c => c == ' ' || c == '\t')

def admissible (cs : Chars) :=
  cs.all (fun c => c == '\t' || (32 ≤ c.toNat && c.toNat < 127) ||
    (128 ≤ c.toNat && c.toNat < 192) || c.toNat == 206 || c.toNat == 207)

def cut : Chars → Chars → Option Chars
  | [],xs => some xs
  | c::cs,x::xs => if c = x then cut cs xs else none
  | _,_ => none

def eat (name : String) := cut (bytes name)

def exactLine (name : String) (cs : Chars) := bytes name == cs

def quoted : Reader Text
  | '"'::cs => Text.quoted '"' cs
  | _ => none

def value (last : String) (cs : Chars) : Option Text := do
  let (t,tail) ← quoted cs
  guard (exactLine last tail)
  return t

def quotedList (last : String) : Nat → List Text → Chars → Option (List Text)
  | 0,_,_ => none
  | fuel+1,rev,cs => do
    let (t,xs) ← quoted cs
    if exactLine last xs then return (t::rev).reverse
    quotedList last fuel (t::rev) (← eat ", " xs)

-- Bare regexp literals here are one unescaped non-syntax unit.
def literal : Reader Text
  | '/'::c::'/'::xs =>
    if 32 ≤ c.toNat ∧ c.toNat < 127 ∧ LiteralMatrix.unitAllowed c.toNat = true then
      some ([c.toNat],xs)
    else none
  | _ => none

inductive Item where
  | trivia
  | fixed (s : String)
  | action (a : Action)
  | mimic (v : Flag)
  | hook (s : Text)
  | returns (answer : Text)
  | flags (s : Text)
  | endHook (t expected : Text)
  | openRow (name : Text)
  | constant (t : Text)
  | simple (piece : Piece)
  | assign (piece : Piece)
  | trial (s q : Text)
  | emptyWords (ss : List Text)
  | words (ss : List Text)
  | pattern (q : Text)
  deriving Repr, Lean.ToExpr

end JsProof.Test262.StringReplaceMatrix
