import Test262SmClassLoopRead

/-!
Retain ASI before a closing brace for the expression statement and bare return. A return in a protected block can bypass a nested second try entirely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World Action Handler)


abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

inductive End where | bare | null
  deriving Lean.ToExpr
inductive First where
  | missing
  | leave (value : End)
  deriving Lean.ToExpr
structure Recovery where
  nested : Bool
  value : End
  deriving Lean.ToExpr
structure Program where
  entry : First
  rescue : Recovery
  expected : SmIntrinsicError.Kind
  deriving Lean.ToExpr

def early (ts : Tokens) : Option (End × Tokens) := do
  let t ← take [.word "return"] ts
  if let some rest := tight t then
    if let some more := take [.word "null"] rest then return (.null,← finish more)
  pure (.bare,← finish t)

def first (ts : Tokens) : Option (First × Tokens) := do
  if let some (x,t) := early ts then return (.leave x,t)
  let t ← take [.lp,.word "function",.lp,.rp,.lc,.word "p1",.lp,.word "eval",.lp,.rp,.rp] ts
  let t ← take [.rc,.lp,.rp,.rp] (← finish t)
  pure (.missing,← finish t)

def catchHead := take [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def handler (ts : Tokens) : Option (Recovery × Tokens) := do
  if let some (x,t) := early ts then return (⟨false,x⟩,t)
  let (x,t) ← early (← take [.word "try",.lc] ts)
  pure (⟨true,x⟩,← take [.rc] (← catchHead t))

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← first (← take [.word "class",.word "base",.lc,.rc,
    .word "class",.word "derived",.word "extends",.word "base",.lc,
    .word "constructor",.lp,.rp,.lc,.word "try",.lc] ts)
  let (b,t) ← handler (← catchHead t)
  let (k,t) ← SmClassLoop.error (← take [.rc,.rc,.rc,.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.arrow,.word "new",.word "derived"] (← tight (← take [.comma,.lp,.rp] t))
  let [] ← take [.rp,.semi] ((take [.lp,.rp] t).getD t) | none
  pure ⟨a,b,k⟩

end JsProof.Test262.SmClassCatch
