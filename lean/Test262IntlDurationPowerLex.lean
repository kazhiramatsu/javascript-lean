import Test262PromiseMethodLex

/-!
Recognize exponentiation only at a contiguous double star. A diagnostic may contain exactly one primitive string substitution and one numeric substitution. These fixed templates cannot be spelled by an identifier token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPower
open Values


abbrev Tokens := Runtime.Tokens
open JsProof.Test262.Runtime (Lexeme)

def diagnostic (valid negative : Bool) :=
  "Duration \"${unit}\" " ++ (if valid then "doesn't throw" else "throws") ++
  " when value is ${" ++ (if negative then "-" else "") ++ "value}`"

def marker (valid negative : Bool) : Lexeme :=
  .word (if valid then (if negative then "#ok-" else "#ok+") else (if negative then "#bad-" else "#bad+"))

def consume : List Char → List Char → Option (List Char)
  | [],cs => some cs
  | x::xs,y::ys => if x = y then consume xs ys else none
  | _,[] => none

def template (valid negative : Bool) (cs : List Char) : Option (Lexeme × List Char) := do
  return (marker valid negative,← consume (bytes (diagnostic valid negative)) cs)

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'*'::'*'::cs => do
    return ⟨.word "#power",line⟩::(← scan fuel false cs)
  | fuel+1,line,'`'::cs => do
    let (m,rest) ← template true true cs <|> template true false cs <|>
      template false true cs <|> template false false cs
    return ⟨m,line⟩::(← scan fuel false rest)
  | fuel+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan fuel p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "large duration bound script" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration bound token"
  | some ts => .ok ts
end JsProof.Test262.IntlDurationPower
