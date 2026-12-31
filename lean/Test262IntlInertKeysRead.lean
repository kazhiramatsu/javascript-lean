import Test262IntlCollatorIgnoredRead
import Test262IntlPlainNumberLex

/-!
The argument selects exactly one service and its local bindings.
Each diagnostic repeats its expression, including JSON.stringify
and a second access to the cached format function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlInertKeys
open Values Objects


open PromiseMethod (Reader take)
open IntlCollatorIgnored (beginVar resolve json sameValue loop more Words)
open IntlNumeral.Read (text rows)
open Intl.Options (ascii)
abbrev Tokens := Runtime.Tokens

def next := IntlRoundInput.next
def lexAll := IntlLocaleCut.lexAll next

structure Program where
  locales : List Text
  date : Bool
  raw : Text
  table : Intl.CollatorIgnored.Table
  deriving Lean.ToExpr, Repr

def input : Reader (Bool × Text)
  | ⟨.word "new",_⟩::ts => do
    let (s,t) ← text (← take [.word "Date",.lp,.word "Date",.dot,.word "parse",.lp] ts)
    return ((true,s),← take [.rp,.rp,.semi] t)
  | ts => do
    let (n,t) ← IntlPlainNumber.operand false ts
    return ((false,n.raw),← take [.semi] t)

def format (x : String) : Words :=
  [.word x,.dot,.word "format",.lp,.word "input",.rp]

def instanceWords (date : Bool) : Words :=
  [.word "new",.word "Intl",.dot,.word (if date then "DateTimeFormat" else "NumberFormat"),
    .lp,.lb,.word "locale"]

def base (date : Bool) : Words :=
  let id := if date then "defaultDateTimeFormat" else "defaultNumberFormat"
  [.word "locales"] ++ loop "locale" ++ beginVar id ++ instanceWords date ++ [.rb,.rp,.semi] ++
  beginVar "defaultOptions" ++ [.word id] ++ resolve ++ [.semi] ++
  beginVar "defaultOptionsJSON" ++ json "defaultOptions" ++ [.semi] ++
  beginVar "defaultLocale" ++ [.word "defaultOptions",.dot,.word "locale",.semi] ++
  beginVar "defaultFormatted" ++ format id ++ [.semi] ++ beginVar "keyValues" ++ [.lc]

def trial (date : Bool) := if date then "dateTimeFormat" else "numberFormat"

def nested (date : Bool) : Words :=
  [.semi,.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "keyValues",.rp] ++
  loop "key" ++ [.word "keyValues",.lb,.word "key",.rb] ++ loop "value" ++
  beginVar (trial date) ++ instanceWords date ++ [.plus,.str (ascii "-u-"),.plus,.word "key",
    .plus,.str (ascii "-"),.plus,.word "value",.rb,.rp,.semi] ++
  beginVar "options" ++ [.word (trial date)] ++ resolve ++ [.semi]

def parse (ts : Tokens) : Option Program := do
  let (ls,t) ← rows text 8 (← take (beginVar "locales" ++ [.lb]) ts)
  let ((date,raw),t) ← input (← take ([.semi] ++ beginVar "input") t)
  let (kvs,t) ← more 4 (← take (base date) t)
  let t ← sameValue [.word "options",.dot,.word "locale"] "defaultLocale" (← take (nested date) t)
  let t ← sameValue (json "options") "defaultOptionsJSON" t
  let t ← sameValue (format (trial date)) "defaultFormatted" t
  let [] ← take [.rc,.rp,.semi,.rc,.rp,.semi,.rc,.rp,.semi] t | none
  return ⟨ls,date,raw,kvs⟩
end JsProof.Test262.IntlInertKeys
