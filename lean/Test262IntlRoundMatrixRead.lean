import Test262IntlRoundMatrixEntries

/-!
Match all three tables against the explicit matrix order. Require the names
in the object literal to be ordinary property definitions and reject duplicates
before using Object.keys. The item parameter and the arrow share a line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open IntlDecimalRound (Bag Cases)
open IntlDecimalRound.Read (localeStart languages systems)
open Intl.Options (ascii)
open PromiseMethod (Reader take)
open JsProof.Test262.Runtime (Lexeme)

def constantDeclaration (xs : Words) := Lexeme.word "const" :: xs.drop 1

def first : Words := constantDeclaration localeStart ++ languages ++ constantDeclaration (systems .arab .latn) ++
  [.word "const",.word "expectedResults",.eq,.lc]
def body : Words :=
  [.semi,.word "function",.word "testPrecision",.lp,.word "mode",.rp,.lc,
   .word "Object",.dot,.word "keys",.lp,.word "optionsMatrix",.rp,.dot,.word "forEach",
   .lp,.lp,.word "key",.rp]
def callback : Words :=
  [.lc,.word "testNumberFormat",.lp,.word "locales",.comma,.word "numberingSystems",.comma,.lc,
   .word "...",.word "optionsMatrix",.lb,.word "key",.rb,.comma,.word "roundingPriority",
   .colon,.word "mode",.comma,.word "userGrouping",.colon,.word "false",.rc,.comma,
   .word "expectedResults",.lb,.word "mode",.rb,.lb,.word "key",.rb,.rp,.semi,.rc,.rp,.semi,.rc,
   .lb,.str Mode.more.label,.comma,.str Mode.less.label,.comma,.str Mode.auto.label,.rb,.dot,
   .word "forEach",.lp,.word "testPrecision",.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let (more,t) ← column .more (← take first ts)
  let (less,t) ← column .less t
  let (auto,t) ← column .auto t
  let (args,t) ← dict IntlRoundInput.bag 24 [] (← take [.rc,.semi,.word "const",
    .word "optionsMatrix",.eq,.lc] t)
  let ⟨.arrow,false⟩::t ← take body t | none
  let [] ← take callback t | none
  align args more less auto

end JsProof.Test262.IntlRoundMatrix
