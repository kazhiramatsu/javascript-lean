import Test262IntlDurationComponentsLex

/-!
Parse the explicit NumberFormat calls, ordered push operations and converter options. Both expected decimal strings are built by member lookup, Number.toString, and padStart. The second statement replaces both the option bag and list before computing either result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
open PromiseMethod (take)
namespace Read

def quote (s : String) := Lexeme.str (ascii s)

def head (separator value : String) : List Lexeme :=
  [.word "const",.word "locale",.eq,quote "en",.semi,
   .word "const",.word separator,.eq,quote value,.semi,.word "let",.word "d",.eq,.lc]

def letVar (declare : Bool) (name : String) : List Lexeme :=
  (if declare then [.word "let"] else []) ++ [.word name,.eq]

def push : List Lexeme := [.word "expectedList",.dot,.word "push",.lp]
def numberHead : List Lexeme := [.word "new",.word "Intl",.dot,.word "NumberFormat",.lp,.word "locale"]
def format : List Lexeme := [.rp,.dot,.word "format",.lp]
def lookup (k : String) : List Lexeme := [.word "d",.dot,.word k]

def unitHeader (unit : String) :=
  push ++ numberHead ++ [.comma,.lc,.word "style",.colon,quote "unit",.comma,.word "unit",.colon,
    quote unit,.comma,.word "unitDisplay",.colon,quote "short"]

def integer (unit : String) :=
  unitHeader unit ++ [.rc] ++ format ++ lookup (unit ++ "s") ++ [.rp,.rp,.semi]

def display (k : String) := lookup k ++ [.dot,.word "toString",.lp,.rp]
def padded (k : String) :=
  display k ++ [.dot,.word "padStart",.lp,.number 3,.comma,quote "0",.rp]

def decimal (micro : Bool) :=
  let unit := if micro then "millisecond" else "microsecond"
  unitHeader unit ++ [.comma,.word "minimumFractionDigits",.colon,.number 0,.comma,
    .word "maximumFractionDigits",.colon,.number 9,.comma,.word "roundingMode",.colon,quote "trunc",
    .rc] ++ format ++ display (unit ++ "s") ++ [.plus,.word "decimalSeparator",.plus] ++
    (if micro then padded "microseconds" ++ [.plus] else []) ++ padded "nanoseconds" ++ [.rp,.rp,.semi]

def listHeader : List Lexeme := [.word "new",.word "Intl",.dot,.word "ListFormat",.lp,
  .word "locale",.comma,.lc,.word "type",.colon,quote "unit",.comma,.word "style",.colon]

def formatter : List Lexeme := [.word "new",.word "Intl",.dot,.word "DurationFormat",.lp,
  .word "locale",.comma,.word "dfOpts",.rp]

def assertion : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp,.word "actual",
  .comma,.word "expected"]

def ending (declare : Bool) (diagnostic : List Lexeme) :=
  letVar declare "expected" ++ listHeader ++ [quote "short",.rc] ++ format ++
    [.word "expectedList",.rp,.semi] ++ letVar declare "actual" ++ formatter ++
    [.dot,.word "format",.lp,.word "d",.rp,.semi] ++ assertion ++ diagnostic ++ [.rp,.semi]

def setup (declare : Bool) (options : List Lexeme) :=
  letVar declare "dfOpts" ++ [.lc] ++ options ++ [.rc,.semi] ++ letVar declare "expectedList" ++
    [.lb,.rb,.semi]

def fraction (micro : Bool) (ts : Tokens) : Option Tokens := do
  let k := if micro then "microseconds" else "nanoseconds"
  let t ← take (setup micro [.word k,.colon,quote "numeric"]) ts
  let t ← take (integer "second") t
  let t ← take (if micro then [] else integer "millisecond") t
  let t ← take (decimal micro) t
  take (ending micro [.comma,.word ("#" ++ k)]) t

def subsecond (ts : Tokens) : Option Program := do
  let t ← take (head "decimalSeparator" ".") ts
  let (xs,t) ← IntlDurationPattern.Read.fields 10 t
  let t ← take [.semi] t
  let t ← fraction true t
  let [] ← fraction false t | none
  return .split xs

def combined (ts : Tokens) : Option Program := do
  let t ← take (head "timeSeparator" ":") ts
  let (xs,t) ← IntlDurationPattern.Read.fields 10 t
  let t ← take [.semi] t
  let t ← take (setup true [.word "minutes",.colon,quote "numeric",.comma,.word "seconds",
    .colon,quote "numeric"]) t
  let t ← take (integer "day") t
  let t ← take (integer "hour") t
  let t ← take (push ++ numberHead ++ format ++ lookup "minutes" ++
    [.rp,.plus,.word "timeSeparator",.plus] ++ numberHead ++
    [.comma,.lc,.word "minimumIntegerDigits",.colon,.number 2,.rc] ++ format ++
    lookup "seconds" ++ [.rp,.rp,.semi]) t
  let [] ← take (ending true []) t | none
  return .clock xs

end Read
end JsProof.Test262.IntlDurationComponents
