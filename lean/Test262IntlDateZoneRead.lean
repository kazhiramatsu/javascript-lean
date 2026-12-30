import Test262IntlIterableSyntax
import Test262IntlNumeralLex

/-!
A short-offset array has a length-based expected value. A distinct data-property table is enumerated via Object.keys. Reject extra assertions and a line break before the arrow token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateZone
open Values


open PromiseMethod (Reader take)
open IntlNumeral.Read (Words rows text)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlIterable.lexAll
inductive Program where
  | basic (xs : List Text)
  | table (xs : List (Text × Text))
  deriving Lean.ToExpr, Repr

namespace Read
def entry : Reader (Text × Text) := fun ts => do
  let (k,t) ← text ts
  let (v,t) ← text (← take [.colon] t)
  return ((k,v),t)

def items : Nat → Reader (List (Text × Text))
  | _,⟨.rc,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← entry ts
    match t with
    | ⟨.comma,_⟩::u =>
      let (xs,v) ← items n u
      return (x::xs,v)
    | ⟨.rc,_⟩::u => return ([x],u)
    | _ => none

def binding : Words := [.word "let",.word "validOffsetTimeZones",.eq]

def invocation : Words :=
  [.lc,.word "let",.word "df",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.word "undefined",.comma,.lc,.word "timeZone",.rc,.rp,.semi,.word "let",.word "expected",.eq]

def compute : Words :=
  [.word "timeZone",.semi,.word "if",.lp,.word "expected",.dot,.word "length",.word "#eq",
    .number 3,.rp,.lc,.word "expected",.addEq,.str [58,48,48],.semi,.rc]

def select : Words :=
  [.word "validOffsetTimeZones",.lb,.word "timeZone",.rb,.semi]

def source : Program → Words
  | .basic _ => [.word "validOffsetTimeZones"]
  | .table _ => [.word "Object",.dot,.word "keys",.lp,.word "validOffsetTimeZones",.rp]

def check : Words :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "df",.dot,.word "resolvedOptions",
    .lp,.rp,.dot,.word "timeZone",.comma,.word "expected",.comma,.word "timeZone",.rp,.semi,
    .rc,.rp,.semi]

def input : Reader Program
  | ⟨.lb,_⟩::t => do
    let (xs,t) ← rows text 48 t
    return (.basic xs,t)
  | ⟨.lc,_⟩::t => do
    let (xs,t) ← items 48 t
    return (.table xs,t)
  | _ => none
end Read

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← Read.input (← take Read.binding ts)
  let ⟨.arrow,false⟩::t ← take ([.semi] ++ Read.source p ++
    [.dot,.word "forEach",.lp,.lp,.word "timeZone",.rp]) t | none
  let t ← take Read.invocation t
  let ans := match p with | .basic _ => Read.compute | .table _ => Read.select
  let [] ← take (ans ++ Read.check) t | none
  return p
end JsProof.Test262.IntlDateZone
