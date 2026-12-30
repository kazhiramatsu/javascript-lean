import Test262IntlDurationPowerLex
import ObjectIntlDurationStyles

/-!
Only diagnostic template text is special. Require the expression substitution to be the initialized style identifier. Plain integral fields carry a checked sign and source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationPattern
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Duration (Axis)
open Intl.Duration.Styles (Form)
abbrev Tokens := Runtime.Tokens
abbrev Fields := List (Axis × Int)

structure Program where
  style : Option Form
  always : Bool
  fields : Fields
  deriving Repr, Lean.ToExpr, DecidableEq

def messages : List (String × String) :=
  let stem := "DurationFormat format output using "
  let basic := stem ++ "default style option`"
  let styled := stem ++ "${style} style option`"
  [("#basic",basic),("#basic","Assert " ++ basic),("#style",styled),("#style","Assert " ++ styled)]

def scan (templates : List (String × String)) : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (k,rest) ← templates.findSome? (fun m => do
      return (m.1,← IntlDurationPower.consume (bytes m.2) cs))
    return ⟨.word k,line⟩::(← scan templates n false rest)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan templates n p.after t)

def lexWith (labels : List (String × String)) (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large duration layout" else
  match scan labels (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported duration layout token"
  | some ts => .ok ts

def lexAll := lexWith messages
end JsProof.Test262.IntlDurationPattern
