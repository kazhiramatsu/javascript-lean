import Test262NumericMixedResult

/-!
Parse the exact nesting of signs, table indices, integer subtraction and call arguments. Postfix increments disallow intervening line terminators.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericMixed
open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish)
open NumericSpaces.Read (Words Parser table post loop same)

def lex := NumericSpaces.lex

namespace Read

def introLoop : Words :=
  [.word "for",.lp,.word "var",.word "j",.eq,.number 0,.semi,.word "j",.word "<",.number 10,
   .semi,.word "j"]

def sign : Parser Bool
  | ⟨.str [],_⟩::⟨.semi,_⟩::ts => some (false,ts)
  | ⟨.str [43],_⟩::⟨.semi,_⟩::ts => do
    let ts ← take [.word "var",.word "sign",.eq,.number 1,.semi,
      .word "if",.lp,.word "j",.word "%",.number 2,.word "!==",.number 0,.rp,.lc,
      .word "str",.eq,.str [45],.semi,.word "sign",.eq,.minus,.number 1,.semi,.rc] ts
    return (true,ts)
  | _ => none

def initializeK : Words :=
  [.word "var",.word "num",.eq,.number 0,.semi,.word "var",.word "pow",.eq,.number 1,.semi,
   .word "var",.word "k0",.eq,.word "Math",.dot,.word "max",.lp,.number 2,.comma,
   .word "i",.minus,.word "j",.rp,.semi,.word "for",.lp,.word "var",.word "k",.eq,
   .word "k0",.semi,.word "k",.word "<=",.word "i",.semi,.word "k"]

def append (name : String) : Words :=
  [.lc,.word "str",.eq,.word "str",.plus,.word name,.lb,.word "k",.minus,.number 2,.rb,.semi,.rc]

def body : Words :=
  [.word "if",.lp,.word "k",.word "%",.number 2,.same,.number 0,.rp] ++ append "R_digit1" ++
    [.word "else"] ++ append "R_digit2" ++
    [.word "num",.eq,.word "num",.plus,.lp,.word "i",.plus,.lp,.word "k0",.minus,.word "k",
      .rp,.minus,.number 1,.rp,.star,.word "pow",.semi,
      .word "pow",.eq,.word "pow",.star,.word "i",.semi,.rc]

def check (signedInput : Bool) : Words :=
  same ++ [.word "parseInt",.lp,.word "str",.comma,.word "i",.rp,.comma,.word "num"] ++
    (if signedInput then [.star,.word "sign"] else [])

end Read

def parse (ts : Tokens) : Option Program := do
  let (even,ts) ← table "R_digit1" ts
  let (odd,ts) ← table "R_digit2" ts
  let ts ← loop 36 ts
  let ts ← post (← take Read.introLoop ts)
  let (signedInput,ts) ← Read.sign (← take [.word "var",.word "str",.eq] ts)
  let ts ← post (← take Read.initializeK ts)
  let ts ← take Read.body ts
  let ts ← BufferSlots.Read.finish (← take (Read.check signedInput) ts)
  let [] ← take [.rc,.rc] ts | none
  return ⟨signedInput,even,odd⟩

end JsProof.Test262.NumericMixed
