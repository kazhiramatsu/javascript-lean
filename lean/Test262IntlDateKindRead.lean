import Test262IntlDateKindSyntax

/-!
Each nested callback, each update of the loop counter and each assertion must be present. Require matching method names, same-line returns and same-line arrows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateKind
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open Intl.Options (ascii)
namespace Read
open TemporalLex (take arrow)

def intl : List Lexeme :=
  [.word "new",.word "Intl",.dot,.word "DateTimeFormat",.lp]
def expect : List Lexeme :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma]
def close : List Lexeme := [.rc,.rp,.semi]

def grid (ts : Tokens) : Option Program := do
  let t ← take ([.word "const",.word "us",.eq] ++ intl ++ [.str (ascii "en-US"),.rp,.semi,
    .word "const",.word "instances",.eq,.lc,.word "date",.colon,.word "new",.word "Date",.lp]) ts
  let ⟨.js (.number n),_⟩::t := t | none
  let (items,t) ← arguments true (Scenario.grid n).order (← take [.rp,.comma] t)
  let t ← handler "typeName" "instance" (← take [.rc,.semi] t)
  let t ← handler "anotherTypeName" "anotherInstance" t
  let t ← take ([.word "if",.lp,.word "typeName",.word "#ne",.word "anotherTypeName",
    .rp,.lc] ++ expect ++ [.lp,.rp]) t
  let t ← take [.lc,.word "us",.dot] (← arrow t)
  let (parts,t) ← selected t
  let [] ← take ([.lp,.word "instance",.comma,.word "anotherInstance",.rp,.semi,.rc,.comma,
    .str (ascii "formatRange: bad arguments ("),.plus,.word "typeName",.plus,
    .str (ascii " and "),.plus,.word "anotherTypeName",.plus,.str (ascii ")"),.rp,.semi,.rc]
    ++ close ++ close) t | none
  return ⟨parts,.grid n,items⟩

def testCount (delta : Nat) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word "callCount",.comma,.word "i",.star,.number 2] ++
  (if delta == 0 then [] else [.plus,.number delta]) ++ [.rp,.semi]

def checkStart := expect ++ [.word "function",.lp,.rp,.lc,.word "dtf",.dot]
def checkEnd (left right : String) :=
  [.lp,.word left,.comma,.word right,.rp,.semi] ++ close

def count (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,.word "var",
    .word "invalidDateValue",.eq,.lc,.word "valueOf",.lp,.rp,.lc,
    .word "callCount",.addEq,.number 1,.semi,.word "return"] ts
  let t ← take [.semi,.rc,.rc,.semi,.word "var",.word "objects",.eq,.lb] (← acceptedReturn t)
  let (items,t) ← arguments false Scenario.count.order t
  let t ← take ([.rb,.semi,.word "var",.word "dtf",.eq] ++ intl ++ [.rp,.semi,
    .word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i",.word "#lt",
    .word "objects",.dot,.word "length",.semi,.increment,.word "i",.rp,.lc,
    .word "var",.word "object",.eq,.word "objects",.lb,.word "i",.rb,.semi] ++
    testCount 0 ++ checkStart) t
  let (parts,t) ← selected t
  let [] ← take (checkEnd "invalidDateValue" "object" ++ testCount 1 ++ checkStart ++
    [.word (method parts)] ++ checkEnd "object" "invalidDateValue" ++ testCount 2 ++ [.rc]) t | none
  return ⟨parts,.count,items⟩

end Read

def parse (ts : Tokens) : Option Program := Read.grid ts <|> Read.count ts
end JsProof.Test262.IntlDateKind
