import Test262IntlFormatLex
import ObjectIntlFormatRequest

/-!
Use the source list entries themselves as traversal inputs. Each
locale is undefined or an ordinary singleton array. The option grammar
admits only known primitive-valued properties in their literal order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Format (Locale Choice Money)
open Intl.Options (ascii)
open PromiseMethod (take Reader)
open IntlNumeral.Read (text rows)

def locale : Reader Locale
  | ⟨.word "undefined",_⟩::t => some (.ambient,t)
  | ⟨.lb,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::t => do
      let languages : List Locale := [.de,.thai,.en,.japanese,.arabic]
      let l ← languages.find? fun l => decide (l.tag = some s)
      return (l,t)
  | _ => none

def fixed : Words :=
  [.word "useGrouping",.colon,.word "false",.comma,
   .word "minimumIntegerDigits",.colon,.number 3,.comma,
   .word "minimumFractionDigits",.colon,.number 1,.comma,
   .word "maximumFractionDigits",.colon,.number 3,.rc]

def options : Reader Choice
  | ⟨.word "undefined",_⟩::t => some (.omitted,t)
  | ⟨.lc,_⟩::t => do
    if let some t := take fixed t then return (.fixed,t)
    let (s,t) ← text (← take [.word "style",.colon] t)
    if s = ascii "percent" then return (.percent,← take [.rc] t)
    guard (s = ascii "currency")
    let (c,t) ← text (← take [.comma,.word "currency",.colon] t)
    let units : List Money := [.euro,.dinar,.franc,.fund]
    let m ← units.find? fun m => decide (c = ascii m.name)
    let t ← take [.comma,.word "currencyDisplay",.colon,.str (ascii "symbol"),.rc] t
    return (.currency m,t)
  | _ => none

def array {α : Type} (k : String) (read : Reader α) (ts : Tokens) : Option (List α × Tokens) := do
  let (xs,t) ← rows read 64 (← take [.word "var",.word k,.eq,.lb] ts)
  return (xs,← take [.semi] t)

structure Program where
  mode : Mode
  literals : List Literal
  locales : List Locale
  choices : List Choice
  deriving Repr, Lean.ToExpr

def fmt (args : String) : Words :=
  [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.word "locales",
    .comma,.word args,.rp,.semi]

def variableOf (name : String) := [Lexeme.word "var",.word name,.eq]
def observe (obj arg : String) : Words :=
  [.word obj,.dot,.word "format",.lp,.word arg,.rp,.semi]
def prepared (name : String) := variableOf name ++ fmt "options"
def formatString (arg : String) : Words :=
  [.word arg,.dot,.word "toLocaleString",.lp,.word "locales",.comma,.word "options",.rp,.semi]
def comparison (kind x y : String) : Words := [.word "assert",.dot,.word kind,.lp,.word x,
  .comma,.word y,.comma]

def asString (v : String) : Words :=
  [.word "options",.word "?",.word "JSON",.dot,.word "stringify",.lp,
   .word "options",.rp,.colon,.word v]

end JsProof.Test262.IntlFormat
