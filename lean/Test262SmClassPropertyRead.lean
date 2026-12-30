import Test262SmClassPrototypeInspect

/-!
Source includes the declaration initializer, binding reference, and distinct data spelling. For the static method retain both starting values and every numeric expectation. Require contiguous prefix increment on the same line as return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassProperty
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff)

abbrev piece := SmSuperSpread.piece
abbrev scheme := SmSuperSpread.scheme
abbrev lex := SmSuperSpread.lex

structure Destructure where
  wanted : Text
  field : String
  data : Text
  expected : Text
  deriving Lean.ToExpr

structure Experiment where
  init : Nat
  direct : Nat
  length : Nat
  captured : Nat
  bound : Nat
  deriving Lean.ToExpr

inductive Program where
  | property (x : Destructure)
  | method (x : Experiment)
  deriving Lean.ToExpr

def property (t : Tokens) : Option Program := do
  let (wanted,t) ← textToken (← take [.word "var",.word "key",.eq] t)
  let t ← take [.word "var",.lc,.lb,.word "key",.rb,.colon,.word "foo",.rc,.eq,.lc] (← finish t)
  let (name,t) ← SmSuperSpread.cls t
  guard (name ≠ "__proto__")
  let (data,t) ← textToken (← take [.colon] t)
  let t ← same (← finish (← take [.rc] t))
  let (expected,t) ← textToken (← take [.word "foo",.comma] t)
  guard (← endCheck t).isEmpty
  pure (.property ⟨wanted,name,data,expected⟩)

def staticStart : List Lexeme :=
  [.word "class",.word "X",.lc,.word "static",.word "count",.lp,.rp,.lc,.word "return"]
def staticBody : List Lexeme :=
  [.increment,.word "this",.dot,.word "hits"]
def staticEnd : List Lexeme :=
  [.rc,.word "constructor",.lp,.rp,.lc,.rc,.rc,.word "X",.dot,.word "hits",.eq]
def methodStart (t : Tokens) := do take [.word "X",.dot,.word "count"] (← same t)

def method (t : Tokens) : Option Program := do
  let t ← finish (← take staticBody (← tight (← take staticStart t)))
  let (init,t) ← SmSuperSpread.number (← take staticEnd t)
  let (direct,t) ← SmSuperSpread.number (← take [.lp,.rp,.comma] (← methodStart (← finish t)))
  let t ← take [.word "instanceof",.word "Function",.comma,.word "true"] (← methodStart (← endCheck t))
  let (length,t) ← SmSuperSpread.number (← take [.dot,.word "length",.comma] (← methodStart (← endCheck t)))
  let t ← take [.dot,.word "bind",.lp,.lc,.word "hits",.colon] (← methodStart (← endCheck t))
  let (captured,t) ← SmSuperSpread.number t
  let (bound,t) ← SmSuperSpread.number (← take [.rc,.rp,.lp,.rp,.comma] t)
  guard (← endCheck t).isEmpty
  pure (.method ⟨init,direct,length,captured,bound⟩)

def parse (t : Tokens) : Option Program := property t <|> method t

end JsProof.Test262.SmClassProperty
