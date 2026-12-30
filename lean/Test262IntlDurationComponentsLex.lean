import Test262IntlDurationPatternSyntax

/-!
Read one leading digit and up to nine fractional digits without changing numeric tokens into string tokens. Preserve the coefficient and decimal exponent. The surrounding grammar allows such a literal only in numericValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Duration.Styles (Form)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Fields := IntlDurationPattern.Fields
abbrev StyleMap := List (Axis × Form)

structure Half where
  width : Nat
  amount : Text
  input : Fields
  deriving Repr, Lean.ToExpr

inductive Program where
  | clock (input : Fields)
  | split (input : Fields)
  | varied (input : Fields) (styles : List StyleMap)
  | truncate (rows : List Half)
  deriving Repr, Lean.ToExpr

def message (key : String) :=
  "DurationFormat output when " ++ key ++ " first \"numeric\" unit`"

def decimals : Nat → List Char → Option (Text × List Char)
  | _,[] => some ([],[])
  | 0,c::cs => if idPart c || c == '.' then none else some ([],c::cs)
  | fuel+1,c::cs => do
    if digit c then
      let (tail,t) ← decimals fuel cs
      return (c.toNat::tail,t)
    else
      guard (!idPart c && c != '.')
      return ([],c::cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (key,t) ← ["microseconds","nanoseconds"].findSome? (fun k => do
      return ("#" ++ k,← IntlDurationPower.consume (bytes (message k)) cs))
    return ⟨.word key,line⟩::(← scan n false t)
  | n+1,line,c::cs => do
    if digit c && cs.head? == some '.' then
      let (ds,t) ← decimals 9 cs.tail
      guard (!ds.isEmpty)
      let s := c.toNat::46::ds
      return ⟨.word "#fraction",line⟩::⟨.str s,false⟩::(← scan n false t)
    else
      let (p,t) ← Runtime.Lex.read false line c cs
      return p.emit line (← scan n p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large components script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported components token"
  | some ts => .ok ts

end JsProof.Test262.IntlDurationComponents
