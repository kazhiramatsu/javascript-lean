import Test262ForInScopeLex

/-!
All observed operands and guard expressions are checked in source order.
The spelling of the iteration operator determines the execution model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open ForOf (semi)
open ForOf.Lexical (Probe Answer Place before test failed capture captureBody closure
  sameValue atom assignAtom declaration throws expression bindings lexicalChecks)
open GeneratorMeta (ascii)

def readTdz (ts : Tokens) : Option Program := do
  let ts ← take (throws ++ [.word "function",.lp,.rp,.lc]) ts
  let (v,ts) ← assignAtom [.word "let",.word "x"] ts
  let (immutable,ts) ← declaration (← take [.word "for",.lp] ts)
  let [] ← take [.word "x",.word "in",.lc,.word "x",.rc,.rp,.lc,.rc,.rc,.rp,.semi] ts | none
  pure (.trial (.tdz immutable v) [.referenceError])

def readDigits (ts : Tokens) : Option Program := do
  let ts ← take [.word "let",.word "s",.eq,.str [],.semi,.word "for",.lp,.word "const",
    .word "x",.word "of",.lb,.number 1,.comma,.number 2,.comma,.number 3,.rb,.rp,
    .lc,.word "s",.addEq,.word "x",.semi,.rc] ts
  let (q,[]) ← sameValue [.word "s"] (some "The value of `s` is `'123'`") ts | none
  pure (.trial .digits [q])

def memberCheck (name : String) (ts : Tokens) : Option (List Answer × Tokens) := do
  let what := [Lexeme.word "fns",.dot,.word name]
  let msg := "property definition: \"" ++ name ++ "\""
  let (q,ts) ← sameValue (.word "typeof" :: what) (some msg) ts
  let (r,ts) ← sameValue (what ++ [.lp,.rp]) none ts
  pure ([q,r],ts)

def readMembers (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "fns",.eq,.lc,.rc,.semi,.word "var",.word "obj",.eq,
    .word "Object",.dot,.word "create",.lp,.word "null",.rp,.semi,
    .word "obj",.dot,.word "a",.eq,.number 1,.semi,
    .word "obj",.dot,.word "b",.eq,.number 1,.semi,
    .word "obj",.dot,.word "c",.eq,.number 1,.semi,
    .word "for",.lp,.word "let",.word "x",.word "in",.word "obj",.rp,.lc,
    .word "fns",.lb,.word "x",.rb,.eq] ts
  let (a,ts) ← memberCheck "a" (← take [.semi,.rc] (← closure ts))
  let (b,ts) ← memberCheck "b" ts
  let (c,[]) ← memberCheck "c" ts | none
  pure (.trial .members (a ++ b ++ c))

def disjunction (which : String) : List Lexeme :=
  let name := Lexeme.word ("probe" ++ which)
  [.word "assert",.lp,name,.lp,.rp,.same,.str (ascii "a"),.word "||",
    name,.lp,.rp,.same,.str (ascii "b"),.comma,
    .str (ascii (which ++ " binding is either \"a\" or \"b\"")),.rp,.semi]

def readBoundary (ts : Tokens) : Option Program := do
  let (x,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take [.word "var",.word "probeFirst",.comma,.word "probeSecond",.semi,
    .word "for",.lp,.word "let",.word "x",.word "in",.lc,
    .word "a",.colon,.number 0,.comma,.word "b",.colon,.number 0,.rc,.rp,
    .word "if",.lp,.bang,.word "probeFirst",.rp] ts
  let ts ← take [.semi,.word "else"] (← capture "probeFirst" ts)
  let ts ← semi (← capture "probeSecond" ts)
  let ts ← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word "probeFirst",.lp,.rp,.comma,.word "probeSecond",.lp,.rp,.rp,.semi] ts
  let [] ← take (disjunction "First" ++ disjunction "Second") ts | none
  pure (.boundary x)

end JsProof.Test262.ForInScope
