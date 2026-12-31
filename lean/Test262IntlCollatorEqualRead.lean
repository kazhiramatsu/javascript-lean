import Test262IntlCollatorEqualHex
import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Capture both elements of every input pair. The loop bound, index update,
positive-zero assertion and every operation of the diagnostic formatter
are fixed by the source including the line after return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorEqual
open Values Objects


open PromiseMethod (Reader take)
open IntlNumeral.Read (text rows)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := fun line c cs =>
  if c = '<' then some (.symbol (.word "<"),cs)
  else Runtime.Lex.read false line c cs

def lexAll := IntlLocaleCut.lexAll next

abbrev WordsPair := Text × Text
abbrev Program := List WordsPair

def pair : Reader WordsPair := fun ts => do
  let (x,t) ← text (← take [.lb] ts)
  let (y,t) ← text (← take [.comma] t)
  return ((x,y),← take [.rb] t)

def loop (s : String) : Words := [.word "var",.word "i",.semi,.word "for",.lp,
  .word "i",.eq,.number 0,.semi,.word "i",.word "<",.word s,.dot,.word "length",
  .semi,.word "i",.increment,.rp,.lc]
def arg (i : Nat) : Words := [.word "pair",.lb,.number i,.rb]
def detail (i : Nat) : Words :=
  [.plus] ++ arg i ++ [.plus,.str [32,40],.plus,.word "toU",.lp] ++ arg i ++ [.rp,.plus]

def check : Words :=
  loop "pairs" ++ [.word "var",.word "pair",.eq,.word "pairs",.lb,.word "i",.rb,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "collator",.dot,.word "compare",.lp] ++
    arg 0 ++ [.comma] ++ arg 1 ++ [.rp,.comma,.number 0,.comma,.str headText] ++
    detail 0 ++ [.str splitText] ++ detail 1 ++ [.str [41,46],.rp,.semi,.rc]

def diagnostic : Words :=
  [.word "function",.word "toU",.lp,.word "s",.rp,.lc,.word "var",.word "result",.eq,
    .str [],.semi,.word "var",.word "escape",.eq,.str escape,.semi] ++ loop "s" ++
  [.word "var",.word "hex",.eq,.word "s",.dot,.word "charCodeAt",.lp,.word "i",.rp,
    .dot,.word "toString",.lp,.number 16,.rp,.semi,.word "result",.addEq,.word "escape",
    .dot,.word "substring",.lp,.number 0,.comma,.word "escape",.dot,.word "length",.minus,
    .word "hex",.dot,.word "length",.rp,.plus,.word "hex",.semi,.rc,.word "return"]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "collator",.eq,.word "new",.word "Intl",.dot,
    .word "Collator",.lp,.rp,.semi,.word "var",.word "pairs",.eq,.lb] ts
  let (xs,t) ← rows pair t.length t
  let [⟨.word "result",false⟩,⟨.semi,_⟩,⟨.rc,_⟩] ← take ([.semi] ++ check ++ diagnostic) t | none
  return xs

end JsProof.Test262.IntlCollatorEqual
