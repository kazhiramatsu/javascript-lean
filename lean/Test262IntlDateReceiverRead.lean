import ObjectIntlDateReceiverMethods
import Test262IntlNumeralLex

/-!
Require the full method table, exact own-key loop and both complete assertion forms. In the non-Date branch, the number must be returned by the method, not become a dead statement after ASI.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateReceiver
open Values Objects


open Intl.DateReceiver (Method methods)
open IntlNumeral.Read (Words)
open PromiseMethod (take sameLine)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlNumeral.lexAll
inductive Program where
  | nonfinite | foreign
  deriving Repr, Lean.ToExpr

namespace Read

def q (s : String) := Runtime.Lexeme.str (Intl.Options.ascii s)
def pair (m : Method) : Words :=
  [.word m.name,.colon,.word "Date",.dot,.word "prototype",.dot,.word m.name]
def functions : Words :=
  [.word "var",.word "functions",.eq,.lc] ++ List.intercalate [.comma] (methods.map pair) ++ [.rc,.semi]
def start : Words := [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "functions",.rp,
  .dot,.word "forEach",.lp,.word "function",.lp,.word "p",.rp,.lc,
  .word "var",.word "f",.eq,.word "functions",.lb,.word "p",.rb,.semi]
def close : Words := [.rc,.rp,.semi]
def table : Words := [.word "var",.word "invalidValues",.eq,.lb]
def rows : Words := [.word "invalidValues",.dot,.word "forEach",.lp,.word "function",.lp,
  .word "value",.rp,.lc]
def result : Words := [.word "var",.word "result",.eq,.word "f",.dot,.word "call",.lp]

def fixed : Words :=
  [.word "NaN",.comma,.word "Infinity",.comma,.minus,.word "Infinity",.rb,.semi] ++
  start ++ rows ++ result ++ [.word "new",.word "Date",.lp,.word "value",.rp,.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "result",.comma,q "Invalid Date",.comma,
    q "Date.prototype.",.plus,.word "p",.plus,q " did not return \"Invalid Date\" for ",.plus,
    .word "value",.rp,.semi] ++ close ++ close

def other (ts : Tokens) : Option Program := do
  let t ← take [.word "undefined",.comma,.word "null",.comma,.number 5,.comma,q "5",.comma,
    .word "false",.comma,.lc,.word "valueOf",.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  guard (sameLine t)
  let t ← take ([.number 5,.semi,.rc,.rc,.rb,.semi] ++ start ++ rows) t
  let t ← take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ++ result ++ [.word "value",.rp,.semi,.rc,.comma]) t
  let [] ← take ([q "Date.prototype.",.plus,.word "p",.plus,q " did not reject this = ",.plus,
    .word "value",.plus,q ".",.rp,.semi] ++ close ++ close) t | none
  return .foreign
end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take (Read.functions ++ Read.table) ts
  if let some [] := take Read.fixed t then return .nonfinite
  Read.other t
end JsProof.Test262.IntlDateReceiver
