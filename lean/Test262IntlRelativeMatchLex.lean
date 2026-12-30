import Test262IntlRelativeCalls

/-!
Only standalone identifier substitutions are permitted in diagnostic
templates. The parser checks the entire ordered list of identifier
names against the active loop scopes. A less-than token also must
remain separate from composite operators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlRelative (Method Input)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens

structure Trial where
  input : Input
  expected : Number
  label : Option Text
  deriving Repr, Lean.ToExpr

inductive Case where
  | unit (names : List Text)
  | numeric (rows : List Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  probe : Method
  invoked : Method
  test : Case
  deriving Repr, Lean.ToExpr

private def literal (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '\\' && c != '$' && c != '`'

private def template : Nat → List Char → Option (List String × List Char)
  | 0,_ | _,[] => none
  | _,'`'::tail => some ([],tail)
  | n+1,'$'::'{'::c::cs => do
    let (.symbol (.word id),'}'::left) ← Runtime.Lex.read false false c cs | none
    let (ids,rest) ← template n left
    return (id::ids,rest)
  | n+1,c::cs => if literal c then template n cs else none

private def tag : List String → Option Lexeme
  | ["unit","unit"] => some (.word "#unit")
  | ["unit","unit","i"] => some (.word "#unit.i")
  | ["name","number"] => some (.word "#numeric")
  | ["name","number","i"] => some (.word "#numeric.i")
  | _ => none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (vars,rest) ← template (n+1) cs
    return ⟨← tag vars,line⟩::(← scan n false rest)
  | n+1,line,'<'::cs => do
    guard (cs.head? != some '=' && cs.head? != some '<' && cs.head? != some '!')
    return ⟨.word "#less",line⟩::(← scan n false cs)
  | n+1,line,c::cs => do
    let (part,more) ← PromiseMethod.extra line c cs
    return part.emit line (← scan n part.after more)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 16384 then reject "syntax" "large RelativeTimeFormat Script"
  else match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported RelativeTimeFormat token"
  | some ts => .ok ts
end JsProof.Test262.IntlRelativeMatch
