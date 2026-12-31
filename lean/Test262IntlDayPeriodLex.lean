import Test262PromiseMethodLex
import Test262IntlLocaleCut
import Test262IntlDateFractionSyntax
import ObjectIntlDayPeriodPattern

/-!
A closed diagnostic template subgrammar. The sole substitution is
the unmodified local message argument. Preserve line boundaries for
postfix ++ and restricted return productions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDayPeriod
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.DayPeriod (Width)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def diagnostic (s : String) := "`" ++ s ++ "${message}`"
def templates := ["length should be 1, ","part type is dayPeriod. ","length should be 3, ",
  "hour part value. ","hour part type. ","literal part value. ","literal part type. ",
  "expected part value. ","expected part type. "]

def next : IntlLocaleCut.Step := fun line c cs =>
  match c,cs with
  | '<',_ => some (.symbol (.word "<"),cs)
  | '>','='::t => some (.symbol (.word ">="),t)
  | '?',_ => some (.symbol (.word "?"),cs)
  | '%',_ => some (.symbol (.word "%"),cs)
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '`',_ => templates.findSome? fun s => IntlDateFraction.extra (diagnostic s) (c::cs)
  | _,_ => PromiseMethod.extra line c cs

def lexAll := IntlLocaleCut.lexAll next

structure Program where
  labels : List Text
  width : Width
  numeric : Width
  parts : Bool
  deriving Lean.ToExpr, Repr

def str (s : String) := Lexeme.str (ascii s)
def dot (s : String) : Words := [.dot,.word s]

def noLine (expected : Lexeme) : Tokens → Option Tokens
  | ⟨k,false⟩::ts => if k = expected then some ts else none
  | _ => none

def loop (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "for",.lp,.word "var",.word "h",.eq,.number 0,.semi,
    .word "h",.word "<",.number 24,.semi,.word "h"] ts
  let ts ← noLine .increment ts
  take [.rp,.lc] ts

def width : Reader Width
  | ⟨.str s,_⟩::ts =>
    if s = ascii "long" then some (.long,ts)
    else if s = ascii "short" then some (.short,ts)
    else if s = ascii "narrow" then some (.narrow,ts)
    else none
  | _ => none

def formatter (numeric : Bool) (ts : Tokens) : Option (Width × Tokens) := do
  let ts ← take [.word "var",.word (if numeric then "numericFormatter" else "formatter"),
    .eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp,str "en",.comma,
    .lc,.word "dayPeriod",.colon] ts
  let (w,ts) ← width ts
  let ts ← if numeric then take [.comma,.word "hour",.colon,str "numeric"] ts else some ts
  let ts ← take [.rc,.rp,.semi] ts
  return (w,ts)
end JsProof.Test262.IntlDayPeriod
