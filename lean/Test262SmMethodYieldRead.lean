import Test262SmMethodGrammar
import Test262SmClassPrototypeInspect
import Test262SmClassConstructGenerate

/-!
Parse the helper, all dynamic Function bodies, suspensions in two property names, prototype check, strict generator methods and the final invalid construction. Keep the values sent and read independent. Require the directive's raw spelling.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodYield
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

abbrev piece := SmMethodGrammar.piece
abbrev scheme := SmMethodGrammar.scheme
abbrev lex := SmMethodGrammar.lex

structure Pair where
  pause : Nat
  literal : Nat
  deriving Lean.ToExpr

structure Test where
  done : Bool
  value : Nat
  sent : Text
  deriving Lean.ToExpr

structure Reading where
  name : String
  expected : Nat
  deriving Lean.ToExpr

structure Row where
  first : Pair
  second : Pair
  left : Test
  right : Test
  completed : Bool
  inspect : Reading
  other : Reading
  proto : Bool
  deriving Lean.ToExpr

structure Unary where
  input : Nat
  expected : Nat
  deriving Lean.ToExpr

structure Program where
  errors : List Text
  row : Row
  yielded : Unary
  returned : Unary
  rejected : Nat
  deriving Lean.ToExpr

def property (t : Tokens) : Option (Pair × Tokens) := do
  let (s,t) ← number (← tight (← take [.lb,.word "yield"] t))
  let (v,t) ← number (← take [.rb,.colon] t)
  pure (⟨s,v⟩,t)

def openMethod := take [.word "var",.word "b",.eq,.lc,.star,.word "g",.lp,.rp,.lc,
  .word "var",.word "a",.eq,.lc]

def begin (t : Tokens) := do
  let t ← take [.word "return"] (← finish (← take [.rc] t))
  let t ← finish (← take [.word "a"] (← tight t))
  let t ← finish (← take [.rc,.rc] t)
  let t ← finish (← take [.word "var",.word "it",.eq,.word "b",.dot,.word "g",.lp,.rp] t)
  finish (← take [.word "var",.word "next",.eq,.word "it",.dot,.word "next",.lp,.rp] t)

def doneAt (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.word "next",.dot,.word "done",.comma] (← same t))
  pure (b,← endCheck t)

def resume (t : Tokens) : Option (Test × Tokens) := do
  let (b,t) ← doneAt t
  let (n,t) ← number (← take [.word "next",.dot,.word "value",.comma] (← same t))
  let (s,t) ← textToken (← take [.word "next",.eq,.word "it",.dot,.word "next",.lp] (← endCheck t))
  pure (⟨b,n,s⟩,← finish (← take [.rp] t))

def reading (t : Tokens) : Option (Reading × Tokens) := do
  let (x,t) ← cls (← take [.word "next",.dot,.word "value",.dot] (← same t))
  let (v,t) ← number (← take [.comma] t)
  pure (⟨x,v⟩,← endCheck t)

def prototype (t : Tokens) : Option (Bool × Tokens) := do
  let (b,t) ← booleanToken (← take [.word "b",.dot,.word "g",.dot,.word "hasOwnProperty",.lp,
    .str (ascii "prototype"),.rp,.comma] (← same t))
  pure (b,← endCheck t)

def generator (t : Tokens) : Option (Row × Tokens) := do
  let (a,t) ← property (← openMethod t)
  let (b,t) ← property (← take [.comma] t)
  let (x,t) ← resume (← begin t)
  let (y,t) ← resume t
  let (z,t) ← doneAt t
  let (u,t) ← reading t
  let (v,t) ← reading t
  let (proto,t) ← prototype t
  pure (⟨a,b,x,y,z,u,v,proto⟩,t)

def strictMethod (computed : Bool) (t : Tokens) : Option (Unary × Tokens) := do
  let t ← if computed then take [.word "a",.eq,.lc,.star,.lb,.str (ascii "b"),.rb] t
    else take [.word "var",.word "a",.eq,.lc,.star,.word "b"] t
  let t ← take [.lp,.word "c",.rp,.lc,SmGeneratorSyntax.directive,.semi,
    .word (if computed then "return" else "yield")] t
  let t ← finish (← take [.word "c"] (← tight t))
  let (n,t) ← number (← take [.word "a",.dot,.word "b",.lp] (← same
    (← finish (← take [.rc,.rc] t))))
  let (v,t) ← number (← take [.rp,.dot,.word "next",.lp,.rp,.dot,.word "value",.comma] t)
  pure (⟨n,v⟩,← endCheck t)

def invalidNew (t : Tokens) : Option Nat := do
  let (n,t) ← number (← tight (← take [.word "a",.eq,.lc,.star,.word "g",.lp,.rp,.lc,.word "yield"] t))
  let t ← finish (← take [.rc,.rc] (← finish t))
  let t ← take [.lc,.word "new",.word "a",.dot,.word "g"] (← SmClassPrototype.throws t)
  guard (← endCheck (← take [.rc] (← finish t))).isEmpty
  pure n

def parse (t : Tokens) : Option Program := do
  let (errors,t) ← SmMethodGrammar.series 30 (← SmMethodGrammar.helper t)
  let (row,t) ← generator t
  let (a,t) ← strictMethod false t
  let (b,t) ← strictMethod true t
  pure ⟨errors,row,a,b,← invalidNew t⟩

end JsProof.Test262.SmMethodYield
