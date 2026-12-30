import Test262IntlRejectLex
import ObjectIntlCatalogKeyReject

/-!
Separate key-conversion shapes. A custom toString may not have
a line terminator between return and the literal. Preserve embedded
NUL, exact method spelling, and the order of all negative tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogKeys
open Values Objects


open Intl.Catalogue.Keys
open Intl.Options (ascii)
open PromiseMethod (take Reader)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlReject.lexAll

inductive Program where
  | coerce
  | invalid (xs : List Input)
  deriving Repr, Lean.ToExpr

namespace Read

abbrev Words := List Runtime.Lexeme

def test : Words := [.word "Intl",.dot,.word "supportedValuesOf",.lp]
def same : Words := [.word "assert",.dot,.word "compareArray",.lp] ++ test
def endSame : Words := [.rp,.comma,.word "calendars",.rp,.semi]
def expect (name : String) : Words :=
  [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc] ++ test

def coerce (ts : Tokens) : Option Program := do
  let k := Runtime.Lexeme.str calendar
  let t ← take ([.word "const",.word "calendars",.eq] ++ test ++ [k,.rp,.semi]) ts
  let t ← take (same ++ [.word "new",.word "String",.lp,k,.rp] ++ endSame) t
  let ⟨.str x,false⟩::t ← take [.word "let",.word "obj",.eq,.lc,.word "toString",
    .lp,.rp,.lc,.word "return"] t | none
  guard (x = calendar)
  let t ← take ([.semi,.rc,.rc,.semi] ++ same ++ [.word "obj"] ++ endSame) t
  let [] ← take (expect "TypeError" ++ [.word "Symbol",.lp,.rp,.rp,.semi,.rc,.rp,.semi]) t | none
  return .coerce

def arg : Reader Input
  | ⟨.str x,_⟩::t => some (.raw x,t)
  | ⟨.word "undefined",_⟩::t => some (.atom .absent,t)
  | ⟨.word "null",_⟩::t => some (.atom .nil,t)
  | ⟨.word "true",_⟩::t => some (.atom .on,t)
  | ⟨.word "false",_⟩::t => some (.atom .off,t)
  | ⟨.word "NaN",_⟩::t => some (.atom .nan,t)
  | ⟨.number 0,_⟩::t => some (.atom .zero,t)
  | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word "PI",_⟩::t => some (.atom .pi,t)
  | ⟨.word "#big",_⟩::⟨.number 123,false⟩::t => some (.atom .integer,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.atom .record,t)
  | ⟨.lb,_⟩::⟨.rb,_⟩::t => some (.atom .array,t)
  | _ => none

def arguments : Nat → Reader (List Input)
  | _,⟨.rb,_⟩::t => some ([],t)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← arg ts
    let ⟨.comma,_⟩::t := t | none
    let (rest,t) ← arguments n t
    return (x::rest,t)

def rejected (ts : Tokens) : Option Program := do
  let (xs,t) ← arguments ts.length (← take [.word "const",.word "invalidKeys",.eq,.lb] ts)
  guard (!xs.isEmpty)
  guard ((xs.countP fun x => match x with | .atom .array => true | _ => false) ≤ 1)
  guard ((xs.countP fun x => match x with | .atom .record => true | _ => false) ≤ 1)
  let t ← take [.semi,.word "for",.lp,.word "let",.word "key",.word "of",
    .word "invalidKeys",.rp,.lc] t
  let [] ← take (expect "RangeError" ++ [.word "key",.rp,.semi,.rc,.comma,
    .str (ascii "key: "),.plus,.word "key",.rp,.semi,.rc]) t | none
  return .invalid xs

end Read

def parse (ts : Tokens) := Read.coerce ts <|> Read.rejected ts
end JsProof.Test262.IntlCatalogKeys
