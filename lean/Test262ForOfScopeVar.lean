import Test262ForOfScopeTerms

/-!
A var redeclaration with no initializer does not write. Repeated
binding identifiers in a var array pattern write in order. The two
bare-let forms require ASI and are admitted only in noStrict Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def readPattern (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "value",.semi,.word "for",.lp,.word "let",.lb,
    .word "x",.rb,.word "of",.lb,.lb] ts
  let (v,ts) ← atom ts
  let ts ← take [.rb,.rb,.rp,.lc,.word "value",.eq,.word "x",.semi,.rc] ts
  let (ty,ts) ← sameValue [.word "typeof",.word "x"] (some "binding is block-scoped") ts
  let (result,[]) ← sameValue [.word "value"] none ts | none
  pure (.compare (.pattern v) [ty,result])

def counted :=
  take [.word "var",.word "iterCount",.eq,.number 0,.semi,.word "for",.lp,.word "var"]

def countedEnd (id : String) (xs : List Atom) (ts : Tokens) : Option Program := do
  let (w,ts) ← sameValue [.word id] none ts
  let (n,[]) ← sameValue [.word "iterCount"] none (← take [.rc] (← addOne "iterCount" ts)) | none
  pure (.compare (.varWrites xs) [w,n])

def duplicate (ts : Tokens) : Option Program := do
  let ts ← take [.lb,.word "x",.comma,.word "x",.rb,.word "of",.lb] (← counted ts)
  let (x,y,ts) ← readPair ts
  countedEnd "x" [x,y] (← take [.rb,.rp,.lc] ts)

def simple (sloppy : Bool) (ts : Tokens) : Option Program := do
  let id := if sloppy then "let" else "x"
  let ts ← take [.word id,.word "of",.lb] (← counted ts)
  let (x,ts) ← atom ts
  let ts ← take [.rb,.rp,.lc] ts
  let ts ← if sloppy then some ts else take [.word "var",.word "x",.semi] ts
  countedEnd id [x] ts

def asi (ts : Tokens) : Option Program := do
  let ts ← take [.word "for",.lp,.word "var",.word "x",.word "of",
    .lb,.rb,.rp,.word "let"] ts
  let some t := ts.head? | none
  guard t.line
  if let some [] := take [.lc,.rc] ts then pure (.asi none)
  else
    let (v,[]) ← assignAtom [.word "x"] ts | none
    pure (.asi (some v))

end JsProof.Test262.ForOf.Lexical
