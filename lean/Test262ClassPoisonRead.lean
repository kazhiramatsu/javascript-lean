import Test262ClassPoisonSequence
import Test262AsyncFromSyncSyntax

/-!
The first two observations are expectations from source. The four throwing operations require the correct property and order, a fresh object argument and an uninterrupted return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassPoison
open JsProof.Objects
open GeneratorMeta (V key str num flag ascii)
open FunctionAccess (Log Layout property parent poison invoke)
open FunctionNew (Store deny)
open TargetSuper (proto constructor fresh origin)

open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken tight booleanToken)
abbrev lex := AsyncFromSync.lexAll

inductive Program where
  | classes (expression : Bool) (base sub : Expectations)
  | heritage
  deriving Repr, Lean.ToExpr

def trigger := [Lexeme.word "assert",.dot,.word "throws",.lp,.word "TypeError",
  .comma,.word "function",.lp,.rp,.lc]
def close := [Lexeme.semi,.rc,.rp,.semi]

def own (name field : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let (v,ts) ← booleanToken (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "hasOwnProperty",.lp,.str (ascii field),.rp,.comma] ts)
  let (_,ts) ← textToken (← take [.comma] ts)
  pure (v,← take [.rp,.semi] ts)

def propertyTests (name field : String) (ts : Tokens) : Option Tokens := do
  let ref := [Lexeme.word name,.dot,.word field]
  let ts ← tight (← take (trigger ++ [.word "return"]) ts)
  take (ref ++ close ++ trigger ++ ref ++ [.eq,.lc,.rc] ++ close) ts

def group (expr child : Bool) (ts : Tokens) : Option (Expectations × Tokens) := do
  let name := if child then "SubClass" else "BaseClass"
  let introClass :=
    if expr then [Lexeme.word "var",.word name,.eq,.word "class"]
    else [.word "class",.word name]
  let parentCode := if child then [Lexeme.word "extends",.word "BaseClass"] else []
  let endClass := if expr then [Lexeme.semi] else []
  let ts ← take (introClass ++ parentCode ++ [.lc,.rc] ++ endClass) ts
  let (c,ts) ← own name "caller" ts
  let (a,ts) ← own name "arguments" ts
  let ts ← propertyTests name "caller" ts
  let ts ← propertyTests name "arguments" ts
  pure (⟨c,a⟩,ts)

def hierarchy (ts : Tokens) : Option Program := do
  let expr := (take [.word "var"] ts).isSome
  let (base,ts) ← group expr false ts
  let (derived,[]) ← group expr true ts | none
  pure (.classes expr base derived)

def callee (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "D",.eq,.word "class",.word "extends",.word "function",
    .lp,.rp,.lc,.word "arguments",.dot,.word "callee",.semi,.rc,.lc,.rc,.semi] ts
  let ts ← take (trigger ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "D",
    .rp,.dot,.word "arguments"] ++ close) ts
  let [] ← take (trigger ++ [.word "new",.word "D"] ++ close) ts | none
  pure .heritage

def parse (ts : Tokens) : Option Program := hierarchy ts <|> callee ts

end JsProof.Test262.ClassPoison
