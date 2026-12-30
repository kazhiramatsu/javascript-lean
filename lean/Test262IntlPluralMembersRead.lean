import Test262IntlDateFractionSyntax
import ObjectIntlOptions

/-!
Recognize the four prototype checks with exact method order, receiver list, arguments and diagnostic concatenation. No arbitrary statements or additional callback work are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralMembers
open Values Objects


open Intl.Options (ascii)
open IntlDateFraction (take)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Runtime.Lexeme
abbrev lexAll := IntlDateFraction.lexAll

inductive Program where
  | instanceTest | functions | builtin | unbranded
  deriving Repr, DecidableEq, Lean.ToExpr

def proto : Words := [.word "Intl",.dot,.word "PluralRules",.dot,.word "prototype"]
def value (x : String) := Runtime.Lexeme.str (ascii x)
def same : Words := [.word "assert",.dot,.word "sameValue",.lp]
def throws : Words := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]
def extensible (what : Words) (label : String) : Words :=
  [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp] ++ what ++
  [.rp,.comma,value label,.rp,.semi]

def instanceMsg :=
  "Prototype of object constructed by Intl.PluralRules isn't Intl.PluralRules.prototype; got "

def instanceWords : Words :=
  [.word "var",.word "obj",.eq,.word "new",.word "Intl",.dot,.word "PluralRules",.lp,.rp,.semi,
    .word "var",.word "actualPrototype",.eq,.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "obj",.rp,.semi] ++ same ++ [.word "actualPrototype",.comma] ++ proto ++
    [.comma,value instanceMsg,.plus,.word "actualPrototype",.rp,.semi] ++
    extensible [.word "obj"] "Object constructed by Intl.PluralRules must be extensible."

def builtinTest : Words :=
  extensible proto "Built-in objects must be extensible." ++ same ++
    [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ proto ++
    [.rp,.comma,.word "Object",.dot,.word "prototype",.comma,
      value "Built-in prototype objects must have Object.prototype as their prototype.",.rp,.semi]

def prototypeTest : Words := throws ++ proto ++
  [.dot,.word "select",.lp,.number 0,.rp,.semi,.rc,.comma,
    value "Intl.PluralRules.prototype is not an object that has been initialized as an Intl.PluralRules",
    .rp,.semi]

def member (name : String) : Words := [.word name,.colon] ++ proto ++ [.dot,.word name]
def each (name : String) : Words := [.dot,.word "forEach",.lp,.word "function",.lp,.word name,.rp,.lc]
def endCall : Words := [.rc,.rp,.semi]

def functionsTest : Words :=
  [.word "var",.word "functions",.eq,.lc] ++ member "select" ++ [.comma] ++ member "resolvedOptions" ++
  [.rc,.semi,.word "var",.word "invalidTargets",.eq,.lb,.word "undefined",.comma,.word "null",.comma,
   .word "true",.comma,.number 0,.comma,value "PluralRules",.comma,.lb,.rb,.comma,.lc,.rc,.rb,.semi,
   .word "Object",.dot,.word "getOwnPropertyNames",.lp,.word "functions",.rp] ++ each "functionName" ++
  [.word "var",.word "f",.eq,.word "functions",.lb,.word "functionName",.rb,.semi,
    .word "invalidTargets"] ++ each "target" ++ throws ++
  [.word "f",.dot,.word "call",.lp,.word "target",.rp,.semi,.rc,.comma,
    value "Calling ",.plus,.word "functionName",.plus,value " on ",.plus,.word "target",.plus,
    value " was not rejected.",.rp,.semi] ++ endCall ++ endCall

def Program.body : Program → Words
  | .instanceTest => instanceWords
  | .functions => functionsTest
  | .builtin => builtinTest
  | .unbranded => prototypeTest

def parse (ts : Tokens) : Option Program :=
  ([.instanceTest,.functions,.builtin,.unbranded] : List Program).find?
    (fun p => (take p.body ts).any List.isEmpty)
end JsProof.Test262.IntlPluralMembers
