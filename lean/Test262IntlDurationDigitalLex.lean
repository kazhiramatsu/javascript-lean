import Test262IntlDurationPatternSyntax

/-!
Template diagnostics can interpolate only the initialized style or the current loop's JSON.stringify result. Plain text is side-effect free and limited to printable ASCII without escapes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationDigital
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Fields := IntlDurationPattern.Fields

inductive Config where
  | digital
  | autoHours
  | unspecified
  | digits (size : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Request where
  format : String
  input : Fields
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  formatters : List (String × Config)
  requests : List Request
  loop : Bool
  deriving Repr, Lean.ToExpr

def message : List Char → Option (String × List Char)
  | [] => none
  | '`'::cs => some ("#plain",cs)
  | '$'::'{'::cs =>
    (do return ("#style",← IntlDurationPower.consume (bytes "style} style option`") cs))
    <|> (do return ("#json",← IntlDurationPower.consume (bytes "JSON.stringify(duration)}`") cs))
  | c::cs =>
    if ' ' ≤ c && c ≤ '~' && c != '\\' && c != '$' then message cs else none

def scan : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,line,'`'::cs => do
    let (m,rest) ← message cs
    return ⟨.word m,line⟩::(← scan n false rest)
  | n+1,line,c::cs => do
    let (p,t) ← Runtime.Lex.read false line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : Result Tokens :=
  if s.utf8ByteSize > 8192 then reject "syntax" "large digital display" else
  match scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported digital display token"
  | some ts => .ok ts
end JsProof.Test262.IntlDurationDigital
