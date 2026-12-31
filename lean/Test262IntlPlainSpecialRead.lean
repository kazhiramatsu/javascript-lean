import Test262IntlPlainSpecialLex

/-!
Match all three pairwise comparisons, all three regexp tests and
each assignment inside the loop. A line terminator after return is
forbidden even if the terminator lies in a comment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainSpecial
open Values


open PromiseMethod (take Reader)

def define (name : String) (v : Words) : Words :=
  [.word "var",.word name,.eq] ++ applyCall v

def compare (x y : String) := checkMessage (assertStart false ++ [.word x,.comma,.word y])
def digitTest (name : String) := checkMessage (assertStart true ++
  [.word "hasUnicodeDigits",.dot,.word "test",.lp,.word name,.rp,.comma,.word "false"])

def special (ts : Tokens) : Option Program := do
  let (raw,t) ← concatenate 32 (← take [.word "var",.word "hasUnicodeDigits",.eq,
    .word "new",.word "RegExp",.lp] ts)
  let a := "formattedNaN"
  let b := "formattedInfinity"
  let c := "formattedNegativeInfinity"
  let t ← take ([.rp,.semi] ++ standard ++ define a [.word "NaN"] ++
    define b [.word "Infinity"] ++ define c [.minus,.word "Infinity"]) t
  let (m1,t) ← compare a b t
  let (m2,t) ← compare a c t
  let (m3,t) ← compare b c t
  let (m4,t) ← digitTest a t
  let (m5,t) ← digitTest b t
  let (m6,[]) ← digitTest c t | none
  return .regex raw [m1,m2,m3,m4,m5,m6]

def decl : Words :=
  [.semi,.rc,.rc,.rb,.semi,.word "var",.word "number",.semi,.word "var",.word "i",
    .comma,.word "input",.comma,.word "correctResult",.comma,.word "result",.semi]

def loopBody : Words :=
  [.word "for",.lp,.word "i",.word "in",.word "testData",.rp,.lc,.word "input",.eq,
    .word "testData",.lb,.word "i",.rb,.semi,.word "number",.eq,.plus,.word "input",.semi,
    .word "correctResult",.eq] ++ applyCall [.word "number"] ++ [.word "result",.eq] ++
    applyCall [.word "input"] ++ assertStart true ++ [.word "result",.comma,.word "correctResult",.comma]

def coercion (ts : Tokens) : Option Program := do
  let ⟨.str x,_⟩::t ← take (standard ++ [.word "var",.word "testData",.eq,.lb,.word "undefined",
    .comma,.word "null",.comma,.word "true",.comma]) ts | none
  let ⟨.str y,false⟩::t ← take [.comma,.lc,.word "valueOf",.colon,.word "function",
    .lp,.rp,.lc,.word "return"] t | none
  let ⟨.str pre,_⟩::t ← take (decl ++ loopBody) t | none
  let ⟨.str post,_⟩::t ← take [.plus,.word "input",.plus] t | none
  let [] ← take [.rp,.semi,.rc] t | none
  return .coercion ⟨x,y,pre,post⟩

def parse (ts : Tokens) := special ts <|> coercion ts
end JsProof.Test262.IntlPlainSpecial
