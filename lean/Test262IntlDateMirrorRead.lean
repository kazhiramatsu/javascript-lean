import Test262IntlDateReceiverRead
import Test262IntlNumericAbruptSyntax
import ObjectIntlDateMirrorReject

/-!
Read the table, ordered input arrays and both complete exception-comparison loops. No trailing terms or uninspected callback body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateMirror
open Values Objects


open Intl.DateMirror
open IntlDateReceiver.Read (functions start close q)
open IntlNumericAbrupt.Read (Words badLocale Site declare body)
open PromiseMethod (take)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlDateReceiver.lexAll
inductive Program where
  | attempts
  deriving Lean.ToExpr, Repr

namespace Read
def badOption (o : Opt) : Words :=
  let (k,v) := o.entry
  let token : Runtime.Lexeme := match v with
    | .primitive (.text s) => .str s
    | _ => .word "null"
  [.lc,.word k,.colon,token,.rc]

def route : Site :=
  ⟨false,"DateTimeFormat","format",
    [.word "f",.dot,.word "call",.lp,.word "new",.word "Date",.lp,.rp,.comma],"",true⟩

def locales := declare "locales" (Intl.NumericAbrupt.localeRows.map badLocale)
def options := declare "options" (rows.map badOption)
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take functions ts
  let t ← take Read.locales t
  let t ← take Read.options t
  let t ← take start t
  let t ← take (body Read.route false) t
  let t ← take (body Read.route true) t
  let [] ← take close t | none
  return .attempts
end JsProof.Test262.IntlDateMirror
