import Test262IntlSpeedRead
import ObjectIntlSpeedSpacingData

/-!
The only admitted template expressions are fixed separator references
and diagnostic fields. Compare their entire UTF-8 spelling. Quoted
part values use Text.quoted and a line terminator after return fails.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeedSpacing
open Values Objects


open Intl.Sign (Parts)
open Intl.Speed (Width Sample Table)
open Intl.SpeedSpacing
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (Reader take)
open IntlSpeed.Read (lit)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme
abbrev Raw := List Char

def scan : Raw → Option (Raw × Raw)
  | [] => none
  | '`'::t => some ([],t)
  | c::cs => do
    guard (c.toNat ≥ 32 ∧ c ≠ '\\')
    let (s,t) ← scan cs
    return (c::s,t)

def marker (raw : Raw) := IntlNumeral.Read.template (String.ofList raw)
def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '?',t => some (.symbol (.word "#conditional"),t)
  | '`',t => do
    let (s,t) ← scan t
    return (.symbol (marker s),t)
  | _,_ => IntlSpeed.next line c cs

def lexAll := IntlLocaleCut.lexAll next

def expression (w : Width) (field : String) :=
  "${" ++ w.label ++ "Sep." ++ field ++ "}"

def template (l : Place) (w : Width) (x : Sample) :=
  let initial := if w = .long then headLabel l w ++ expression w "prefix" else ""
  bytes (initial ++ bodyText x ++ expression w "suffix" ++ footLabel l w)

def stamped (l w x) := "#template:" ++ String.ofList (template l w x)

def binding (l : Place) (w : Width) : Words :=
  [.word "const",.word (w.label ++ "Sep"),.eq,.word "getUnitSeparators",
    .lp,lit l.locale.tag,.comma,lit w.label,.rp,.semi]

def declarations (l : Place) := binding l .short ++ binding l .narrow ++ binding l .long

def locale (ts : Tokens) : Option (Place × Tokens) := do
  if let some t := take (declarations .japan) ts then return (.japan,t)
  return (.taiwan,← take (declarations .taiwan) ts)

abbrev FormatRow := IntlSpeed.Row String
abbrev PartsRow := Sample × Parts
inductive Program where
  | string (l : Place) (rows : List FormatRow)
  | parts (l : Place) (rows : List PartsRow) (names : Table Names)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.IntlSpeedSpacing
