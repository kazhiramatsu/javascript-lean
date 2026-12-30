import Test262IntlDurationPatternSyntax

/-!
Require the computed property to be the current unit in both literals. Check unary signs independently from the three template messages, each of which is substituted only with the live loop binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationZero
open Values Objects


open Intl.Duration (Axis)
open Intl.Options (ascii)
open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)

abbrev Tokens := Runtime.Tokens

structure Program where
  units : List Axis
  deriving Repr, Lean.ToExpr

def message (negative : Bool) := (if negative then "-" else "+") ++
  "0 ${unit} is the empty string when display is \"auto\"`"

def lexAll : String → Result Tokens := IntlDurationPattern.lexWith
  [("#positive",message false),("#negative",message true),
   ("#both","-0 ${unit} produces the same output as +0 ${unit} when display is \"always\"`")]

namespace Read

def names : Nat → Reader (List Axis)
  | _,⟨.rb,_⟩::t => some ([],t)
  | n+1,⟨.str s,_⟩::⟨.comma,_⟩::t => do
    let k ← Intl.Duration.Styles.ordered.find? (fun k => decide (ascii k.name = s))
    let (rest,t) ← names n t
    return (k::rest,t)
  | _,_ => none

def binding (negative : Bool) := if negative then "negativeZero" else "positiveZero"

def assign (negative : Bool) : List Lexeme :=
  [.word "let",.word (binding negative),.eq,.lc,.lb,.word "unit",.rb,.colon,
    if negative then .minus else .plus,.number 0,.comma,.rc,.semi]

def format (setting : String) : List Lexeme :=
  [.word "let",.word setting,.eq,.word "new",.word "Intl",.dot,.word "DurationFormat",
    .lp,.str (ascii "en"),.comma,.lc,.lb,.word "unit",.plus,.str (ascii "Display"),
    .rb,.colon,.str (ascii setting),.rc,.rp,.semi]

def assertion (setting : String) (negative : Bool) (goal : Lexeme) (marker : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word setting,.dot,.word "format",.lp,
    .word (binding negative),.rp,.comma,goal,.comma,.word marker,.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "units",.eq,.lb] ts
  let (xs,t) ← Read.names 10 t
  let t ← take [.semi,.word "for",.lp,.word "let",.word "unit",.word "of",.word "units",.rp,.lc] t
  let t ← take (Read.assign false) t
  let t ← take (Read.assign true) t
  let t ← take (Read.format "auto") t
  let t ← take (Read.assertion "auto" false (.str []) "#positive") t
  let t ← take (Read.assertion "auto" true (.str []) "#negative") t
  let t ← take (Read.format "always") t
  let t ← take [.word "let",.word "expected",.eq,.word "formatDurationFormatPattern",.lp,
    .word "always",.comma,.word "positiveZero",.rp,.semi] t
  let t ← take (Read.assertion "always" true (.word "expected") "#both") t
  let [] ← take [.rc] t | none
  return ⟨xs⟩
end JsProof.Test262.IntlDurationZero
