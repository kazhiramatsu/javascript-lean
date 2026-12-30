import ObjectIntlDisplayCodeSyntax
import Test262PromiseMethodLex

/-!
A complete reader for a single DisplayNames constructor followed by ordered .of assertions. Both result kind and requested exception class come from the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDisplayCode
open Values Objects


open Intl.DisplayCode (Category)
open Intl.Options (ascii)
open PromiseMethod (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll

structure Query where
  code : Text
  stringResult : Bool
  message : Text
  deriving Repr, Lean.ToExpr

structure Program where
  target : Category
  items : List Query
  deriving Repr, Lean.ToExpr

namespace Read
abbrev Words := List Runtime.Lexeme

def create (target : Category) : Words :=
  [.word "var",.word "displayNames",.eq,.word "new",.word "Intl",.dot,.word "DisplayNames",
   .lp,.word "undefined",.comma,.lc,.word "type",.colon,.str (ascii target.name),.rc,.rp,.semi]

def category : Reader Category := fun ts =>
  (do return (.calendar,← take (create .calendar) ts)) <|>
  (do return (.dateTimeField,← take (create .dateTimeField) ts)) <|>
  (do return (.region,← take (create .region) ts)) <|>
  (do return (.language,← take (create .language) ts))

def expectation : Reader Bool := fun ts =>
  (do return (true,← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] ts)) <|>
  (do return (false,← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,
    .word "function",.lp,.rp,.lc] ts))

def query (ts : Tokens) : Option (Query × Tokens) := do
  let (positive,t) ← expectation ts
  let ⟨.str value,_⟩::t ← take [.word "displayNames",.dot,.word "of",.lp] t | none
  let close : Words := if positive then [.rp,.comma,.str (ascii "string"),.comma]
                        else [.rp,.semi,.rc,.comma]
  let ⟨.str message,_⟩::t ← take close t | none
  return (⟨value,positive,message⟩,← take [.rp,.semi] t)

def lines : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (one,more) ← query ts
    return one::(← lines fuel more)

end Read

def parse (ts : Tokens) : Option Program := do
  let (target,tail) ← Read.category ts
  let items ← Read.lines tail.length tail
  guard (!items.isEmpty)
  return ⟨target,items⟩
end JsProof.Test262.IntlDisplayCode
