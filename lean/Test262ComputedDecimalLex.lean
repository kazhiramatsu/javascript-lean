import Test262ComputedLex
import Test262Decimal

/-!
Lex signed operators separately from decimal tokens. Fixed-point
tokens carry the complete unsigned coefficient and scale. Maximal
operator spellings, token boundaries, comments and line terminators
are checked before any key-specific lowering.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.DecimalKeys
open Values Objects

abbrev Tag := WithComputed.Kind
abbrev Simple := WithComputed.Token

structure Fixed where
  coefficient : Nat
  places : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Fixed.value (f : Fixed) : Option Number :=
  Decimal.ofParts false f.coefficient (-Int.ofNat f.places)

inductive Token where
  | plain (t : Simple)
  | decimal (d : Fixed) (line : Bool)
  | power (line : Bool)
  | strictEq (line : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token

def Token.isDecimal : Token → Bool
  | .decimal .. => true
  | _ => false

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

namespace Lex

def digits (value count : Nat) : List Char → Nat × Nat × List Char
  | [] => (value,count,[])
  | c::cs => if digit c then digits (value*10+(c.toNat-48)) (count+1) cs
    else (value,count,c::cs)

def boundary (rest : List Char) : Bool :=
  !rest.head?.any (fun c => idPart c || c == '.' || c == '\\' || c.toNat ≥ 128)

def fraction (line : Bool) (n : Nat) (ts : List Char) : Option (Token × List Char) := do
  let (coefficient,places,rest) := digits n 0 ts
  guard (0 < places && places ≤ 64 && coefficient < 10^20 && boundary rest)
  return (.decimal ⟨coefficient,places⟩ line,rest)

def number (line : Bool) (c : Char) (cs : List Char) : Option (Token × List Char) := do
  guard (digit c && (c != '0' || !cs.head?.any digit))
  let (v,_,rest) := digits (c.toNat-48) 1 cs
  if let '.'::tail := rest then return ← fraction line v tail
  guard (v ≤ WithComputed.limit && boundary rest)
  return (.plain ⟨.natural v,line⟩,rest)

def name (rev : List Char) : List Char → String × List Char
  | [] => (String.ofList rev.reverse,[])
  | c::cs => if idPart c then name (c::rev) cs else (String.ofList rev.reverse,c::cs)

def punctuation : Char → Option Tag
  | '[' => some .lb | ']' => some .rb | '(' => some .lp | ')' => some .rp
  | '{' => some .lc | '}' => some .rc | ';' => some .semi | ',' => some .comma
  | '.' => some .dot | ':' => some .colon | '=' => some .assign
  | '+' => some (.binary .add) | '-' => some (.binary .subtract)
  | '*' => some (.binary .multiply) | '/' => some (.binary .divide)
  | _ => none

def next (line : Bool) (c : Char) (cs : List Char) : Option (Token × List Char) :=
  match c,cs with
  | '\'',_ | '"',_ => do
    let (value,rest) ← Text.quoted c cs
    return (.plain ⟨.text value,line⟩,rest)
  | '.',d::rest =>
    if digit d then fraction line 0 (d::rest) else some (.plain ⟨.dot,line⟩,cs)
  | '=','='::'='::rest => some (.strictEq line,rest)
  | '=','>'::rest => some (.plain ⟨.arrow,line⟩,rest)
  | '*','*'::'='::_ => none
  | '*','*'::rest => some (.power line,rest)
  | '/','/'::_ | '/','*'::_ | '+','+'::_ | '-','-'::_ | '=','='::_
  | '+','='::_ | '-','='::_ | '*','='::_ | '/','='::_ => none
  | _,_ => do
    if digit c then return ← number line c cs
    if idStart c then
      let (key,rest) := name [c] cs
      return (.plain ⟨.word key,line⟩,rest)
    return (.plain ⟨← punctuation c,line⟩,cs)

def scan (line : Bool) (rev : Tokens) : Nat → List Char → Result Tokens
  | _,[] => .ok rev.reverse
  | 0,_ => reject "parser-limit" "computed decimal token limit"
  | n+1,c::cs => do
    if whitespace c then scan (line || c == '\n' || c == '\r') rev n cs
    else
      let some (token,rest) := next line c cs | reject "unsupported-token" "computed decimal token"
      scan false (token::rev) n rest

end Lex

def lexAll (body : String) : Result Tokens :=
  Lex.scan false [] body.utf8ByteSize (bytes body)
end JsProof.Test262.Classes.DecimalKeys
