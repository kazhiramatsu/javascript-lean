import Test262ForInHeadCount

/-!
An identifier named let, a member of the array [let], and the
two ASI cases are all restricted to sloppy scripts. A leading let
followed by '[' instead introduces the lexical binding pattern here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open GeneratorMeta (ascii)
open ForOf.Lexical (atom sameValue assignAtom)
open ForOf (addOne)

def createObject := take [.word "var",.word "obj",.eq,.word "Object",.dot,.word "create",
  .lp,.word "null",.rp,.semi]

def property := take [.word "obj",.dot,.word "key",.eq,.number 1,.semi,.word "for",.lp]

def destructure (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "value",.semi] (← createObject ts)
  let ts ← take [.word "let",.lb,.word "x",.rb,.word "in",.word "obj",.rp,.lc,
    .word "value",.eq,.word "x",.semi,.rc] (← property ts)
  let (t,ts) ← sameValue [.word "typeof",.word "x"] (some "binding is block-scoped") ts
  let (v,[]) ← sameValue [.word "value"] none ts | none
  pure (.compare .capture [t,v])

def inheritedRead (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "let",.comma,.word "value",.semi] (← createObject ts)
  let ts ← take [.word "let",.word "in",.word "obj",.rp,.semi] (← property ts)
  let (a,ts) ← sameValue [.word "let"] (some "IdentifierReference") ts
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Array",.dot,
    .word "prototype",.comma,.str (ascii "1"),.comma,.lc,.word "set",.colon,
    .word "function",.lp,.word "param",.rp,.lc,.word "value",.eq,.word "param",.semi,
    .rc,.rc,.rp,.semi,.word "for",.lp,.lb,.word "let",.rb,.lb,.number 1,.rb,
    .word "in",.word "obj",.rp,.semi] ts
  let (b,[]) ← sameValue [.word "value"] (some "MemberExpression") ts | none
  pure (.compare .setter [a,b])

def skipped (ts : Tokens) : Option Program := do
  let [] ← take [.word "for",.lp,.word "let",.word "in",.lc,.rc,.rp,.lc,.rc] ts | none
  pure .skipped

def asi (ts : Tokens) : Option Program := do
  let ts ← take [.word "for",.lp,.word "var",.word "x",.word "in",
    .word "null",.rp,.word "let"] ts
  let some nxt := ts.head? | none
  guard nxt.line
  if let some [] := take [.lc,.rc] ts then pure (.asi none)
  else
    let (v,[]) ← assignAtom [.word "x"] ts | none
    pure (.asi (some v))

def read (mode : Mode) (ts : Tokens) : Option Program :=
  match mode with
  | .both => count .declared ts <|> count .bare ts <|> count .grouped ts <|>
      count .member ts <|> count .variable ts <|> count .again ts <|>
      count .twice ts <|> destructure ts
  | .sloppy => count .letName ts <|> inheritedRead ts <|> skipped ts <|> asi ts

end JsProof.Test262.ForInHead
