import Test262IntlSegmentIndexRead
import ObjectIntlNumericAbruptRequest

/-!
Three direct call sites share the same control flow. Date forwarding can use the same complete statements with a different call head. BigInt literals must be adjacent and are tokenized separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumericAbrupt
open Values Objects


open Intl.NumericAbrupt
open Intl.Options (ascii)
abbrev Program := Family
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSegmentIndex.lexAll
namespace Read
abbrev Words := List Runtime.Lexeme
def q (s : String) := Runtime.Lexeme.str (ascii s)

def badLocale : BadLocale → Words
  | .null => [.word "null"]
  | .nan => [.lb,.word "NaN",.rb]
  | .short => [.lb,q "i",.rb]
  | .underscore => [.lb,q "de_DE",.rb]

def badOption : BadOption → Words
  | .matcher => [.lc,.word "localeMatcher",.colon,.word "null",.rc]
  | .style => [.lc,.word "style",.colon,q "invalid",.rc]
  | .missing => [.lc,.word "style",.colon,q "currency",.rc]
  | .money => [.lc,.word "style",.colon,q "currency",.comma,.word "currency",.colon,.str code,.rc]
  | .significant => [.lc,.word "maximumSignificantDigits",.colon,.minus,.word "Infinity",.rc]
  | .usage => [.lc,.word "usage",.colon,q "invalid",.rc]
  | .sensitivity => [.lc,.word "sensitivity",.colon,q "invalid",.rc]

def label (options : Bool) := if options then "options" else "locales"
def name (isFor options : Bool) := label options ++ if isFor then "Inputs" else ""

def declare (n : String) (rows : List Words) : Words :=
  [.word "var",.word n,.eq,.lb] ++ List.intercalate [.comma] rows ++ [.rb,.semi]

def declarations (f : Family) : Words :=
  let useFor := decide (f = .bigint)
  declare (name useFor false) (localeRows.map badLocale) ++
    declare (name useFor true) ((optionRows f.owner).map badOption)

structure Site where
  loop : Bool
  owner : String
  binding : String
  invoke : Words
  label : String
  date : Bool := false

def site : Family → Site
  | .number => ⟨false,"NumberFormat","format",[.lp,.number 0,.rp,.dot,.word "toLocaleString",.lp],
    "Number.prototype.toLocaleString",false⟩
  | .bigint => ⟨true,"NumberFormat","format",[.word "#0n",.dot,.word "toLocaleString",.lp],
    "BigInt.prototype.toLocaleString",false⟩
  | .string => ⟨false,"Collator","collator",[q "",.dot,.word "localeCompare",.lp,q "",.comma],
    "String.prototype.localeCompare",false⟩

def args (options : Bool) : Words :=
  if options then [.lb,.rb,.comma,.word "options"] else [.word "locales"]

def beginLoop (useFor options : Bool) : Words :=
  if useFor then [.word "for",.lp,.word "const",.word (label options),.word "of",
      .word (name true options),.rp,.lc]
  else [.word (label options),.dot,.word "forEach",.lp,.word "function",
    .lp,.word (label options),.rp,.lc]

def finishLoop (useFor : Bool) : Words := if useFor then [.rc] else [.rc,.rp,.semi]

def diagnostic (options : Bool) : Words :=
  let msg : Words := if options then [.word "JSON",.dot,.word "stringify",.lp,.word "options",.rp]
    else [.word "locales"]
  [.plus] ++ msg ++ [.plus,q ".",.rp,.semi]

def reference (k : Site) (options : Bool) : Words :=
  [.word "var",.word "referenceError",.comma,.word "error",.semi,.word "try",.lc,
    .word "var",.word k.binding,.eq,.word "new",.word "Intl",.dot,.word k.owner,.lp] ++
  args options ++ [.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "referenceError",
    .eq,.word "e",.semi,.rc,.word "assert",.dot,.word "notSameValue",.lp,.word "referenceError",
    .comma,.word "undefined",.comma,q ("Internal error: Expected exception was not thrown by Intl." ++
      k.owner ++ " for " ++ label options ++ " ")] ++ diagnostic options

def assertion (k : Site) (options : Bool) : Words :=
  let suffix := " didn't throw exception for " ++ label options ++ " "
  let prefixWords : Words := if k.date then [q "Date.prototype.",.plus,.word "p",.plus,q suffix]
    else [q (k.label ++ suffix)]
  [.word "assert",.dot,.word "throws",.lp,.word "referenceError",.dot,.word "constructor",.comma,
    .word "function",.lp,.rp,.lc,.word "var",.word "result",.eq] ++
  k.invoke ++ args options ++ [.rp,.semi,.rc,.comma] ++ prefixWords ++ diagnostic options

def body (k : Site) (options : Bool) : Words :=
  beginLoop k.loop options ++ reference k options ++ assertion k options ++ finishLoop k.loop
end Read
end JsProof.Test262.IntlNumericAbrupt
