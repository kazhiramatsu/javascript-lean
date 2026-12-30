import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Parse every signed literal, Number.MIN_VALUE, comparison, message and option. The anchor is always literal zero, with the same captured clock sample in every range call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateFraction
open Values Objects


open JsProof.Test262.Runtime (Lexeme)

open Intl.Options (ascii)

def method (range parts : Bool) :=
  (if range then "formatRange" else "format") ++ (if parts then "ToParts" else "")

structure Program where
  range : Bool
  parts : Bool
  terms : List Term
  deriving Repr,Lean.ToExpr

def header (range parts : Bool) (ts : Tokens) : Option Tokens := do
  let t ← if range && parts then zip true ts else some ts
  let kind := if range then "const" else "var"
  let t ← take [.word kind,.word "dtf",.eq,.word "new",.word "Intl",.dot,
    .word "DateTimeFormat",.lp,.word "undefined",.comma,.lc,
    .word "hour",.colon,.str (ascii "numeric"),.comma,
    .word "minute",.colon,.str (ascii "numeric"),.comma,
    .word "second",.colon,.str (ascii "numeric"),.rc,.rp,.semi] t
  let t ← if range then
      take [.word "const",.word "date",.eq,.word "Date",.dot,.word "now",.lp,.rp,.semi] t
    else if parts then mapping t else some t
  take [.word kind,.word "expected",.eq] t

def operand : Reader (Term × String)
  | ⟨.minus,_⟩::⟨(.number 0),_⟩::t => some ((.zero true,"-0"),t)
  | ⟨.plus,_⟩::⟨(.number 0),_⟩::t => some ((.zero false,"+0"),t)
  | ⟨.minus,_⟩::⟨(.tenths 0 d),_⟩::t => some ((.tenth true d,"-0." ++ toString d),t)
  | ⟨(.tenths 0 d),_⟩::t => some ((.tenth false d,"0." ++ toString d),t)
  | ts => do
    let minus := take [.minus] ts
    let t ← take [.word "Number",.dot,.word "MIN_VALUE"] (minus.getD ts)
    return ((.minimum minus.isSome,if minus.isSome then "-Number.MIN_VALUE" else "Number.MIN_VALUE"),t)

def call (range parts : Bool) : List Lexeme :=
  if parts && !range then [.word "formatAsString",.lp,.word "dtf",.comma]
  else [.word "dtf",.dot,.word (method range parts),.lp]

def rest (range : Bool) : List Lexeme :=
  if range then [.comma,.word "date",.rp] else [.rp]

def row (range parts : Bool) (ts : Tokens) : Option (Term × Tokens) := do
  let t ← if range && parts then take [.word "compare",.lp] ts
    else take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ((x,msg),t) ← operand (← take (call range parts) t)
  let want := ascii (method range parts ++ "(" ++ msg ++ ")")
  let t ← take (rest range ++ [.comma,.word "expected",.comma,.str want,.rp,.semi]) t
  return (x,t)

def rows (range parts : Bool) : Nat → Tokens → Option (List Term)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← row range parts t
    return x::(← rows range parts n t)

def reader (range parts : Bool) (ts : Tokens) : Option Program := do
  let t ← header range parts ts
  let t ← take (call range parts ++ [.number 0] ++ rest range ++ [.semi]) t
  return ⟨range,parts,← rows range parts 32 t⟩

def parse (ts : Tokens) : Option Program :=
  reader false false ts <|> reader false true ts <|> reader true false ts <|> reader true true ts

def verify (p : Program) := !p.terms.isEmpty && p.terms.all Term.valid

end JsProof.Test262.IntlDateFraction
