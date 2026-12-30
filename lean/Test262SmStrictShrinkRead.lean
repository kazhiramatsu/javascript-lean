import Test262SmStrictArraySetup

/-!
A sloppy outer Script with two separately declared functions. Only the second has an exact raw Use Strict Directive. Each receiver is assigned to the same escaped property before any attempted shrink.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictShrink
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictArray (Seed Cells)
open TryCatch (World calls fetch property)


structure Attempt where
  limit : Nat
  returns : Bool
  deriving Repr,Lean.ToExpr

structure Program where
  seed : Seed
  loose : Attempt
  tight : Attempt
  left : Cells
  right : Cells
  deriving Repr,Lean.ToExpr

abbrev lex := SmGeneratorSyntax.lex
def slot := [Lexeme.word "out",.dot,.word "array"]
def define (name : String) := [Lexeme.word "function",.word name,.lp]
def call (name : String) := [Lexeme.word name,.lp,.word "out",.rp]

def method (strict : Bool) (t : Tokens) : Option (Attempt × Tokens) := do
  let t ← take (define (if strict then "strict1" else "nonStrict1") ++ [.word "out",.rp,.lc]) t
  let t ← take (if strict then [SmGeneratorSyntax.directive,.semi] else []) t
  let t ← take ([.word "var",.word "a",.eq] ++ slot ++
    [.eq,.word "arr",.lp,.rp,.semi,.word "a",.dot,.word "length",.eq]) t
  let (n,t) ← numberToken t
  let t ← finish t
  let (returns,t) ← match t with
    | ⟨.word "return",_⟩::tail => do
      pure (true,← finish (← take [.word "a"] (← tight tail)))
    | _ => some (false,t)
  pure (⟨n,returns⟩,← take [.rc] t)

def clear (t : Tokens) := take (slot ++ [.eq,.word "null",.semi]) t

def compare (t : Tokens) : Option (Cells × Tokens) := do
  let t ← take ([.word "assert",.dot,.word "compareArray",.lp] ++ slot ++ [.comma,.lb]) t
  let (cells,t) ← SmStrictArray.arrayCells 14 t
  pure (cells,← finish (← take [.rp] t))

def parse (t : Tokens) : Option Program := do
  let t ← take ([.word "var",.word "out",.eq,.lc,.rc,.semi] ++ define "arr" ++ [.rp,.lc]) t
  let (seed,t) ← SmStrictArray.setup true t
  let (a,t) ← method false t
  let (b,t) ← method true t
  let t ← finish (← take (call "nonStrict1") (← clear t))
  let (left,t) ← compare t
  let t ← take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc] ++ call "strict1") (← clear t)
  let t ← finish (← take [.rc,.rp] (← finish t))
  let (right,[]) ← compare t | none
  pure ⟨seed,a,b,left,right⟩

end JsProof.Test262.SmStrictShrink
