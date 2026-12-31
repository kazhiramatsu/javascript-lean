import Test262SmClassNamesMiddle
import Test262SmClassNamesDisplay

/-!
Complete the Script reader with generator yields, both accessor groups, textual side effects and assignment expressions. Reject newlines after return or throw, extra members or assertions, changed roles and unconsumed suffixes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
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

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

open SmMethodYield (Row property resume doneAt reading)

-- A generator declaration has its own instance prototype. In this
-- script the declaration is called through a lexical binding.
def generator (t : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "function",.star,.word "g",.lp,.rp,.lc,.word "var",.word "a",.eq,.lc] t
  let (a,t) ← property t
  let (b,t) ← property (← take [.comma] t)
  let t ← take [.word "return"] (← finish (← take [.rc] t))
  let t ← take [.word "a",.semi,.rc,.word "var",.word "it",.eq,.word "g",.lp,.rp,.semi,
    .word "var",.word "next",.eq,.word "it",.dot,.word "next",.lp,.rp,.semi] (← tight t)
  let (x,t) ← resume t
  let (y,t) ← resume t
  let (z,t) ← doneAt t
  let (u,t) ← reading t
  let (v,t) ← reading t
  pure (⟨a,b,x,y,z,u,v,true⟩,t)

def getter (n : Nat) (t : Tokens) := do
  let t ← take [.word "get",.lb,.word "expr",.rb,.lp,.rp,.lc,.word "return"] t
  take [.number n,.semi,.rc] (← tight t)

def setter (v : String) (n : Nat) (t : Tokens) := do
  let t ← take [.word "set",.lb,.word "expr",.rb,.lp,.word v,.rp,.lc,.word "throw"] t
  take [.number n,.semi,.rc] (← tight t)

def expectThrow (lhs : List Lexeme) (n : Nat) (t : Tokens) : Option (Nat × Tokens) := do
  let t ← tight (← take [.word "assertThrowsValue",.lp,.lp,.rp] t)
  let t ← take lhs (← take [.arrow,.lc] t)
  let (v,t) ← number (← take [.eq,.number n,.semi,.rc,.comma] t)
  pure (v,← endCheck t)

def pair (repeated : Bool) (t : Tokens) : Option (List Nat × Tokens) := do
  let t ← take [.word "expr",.eq] t
  let t ← if repeated then take [.word "Symbol",.lp,.str (ascii "hey"),.rp] t
    else take [.str (ascii "hey")] t
  let t ← getter 3 (← take [.semi,.word "a",.eq,.lc] t)
  let t ← setter "v" 2 (← take [.comma] t)
  let t ← if repeated then do
    let t ← setter "w" 4 (← take [.comma] t)
    getter 5 (← take [.comma] t)
  else some t
  let lhs : List Lexeme := if repeated then [.word "a",.lb,.word "expr",.rb]
    else [.word "a",.dot,.word "hey"]
  let (x,t) ← sameNumber lhs (← take [.rc,.semi] t)
  let (y,t) ← expectThrow lhs (if repeated then 7 else 5) t
  pure ([x,y],t)

def actions (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "var",.word "log",.eq,.str [],.semi,.word "obj",.eq,.lc,
    .str (ascii "a"),.colon,.word "log",.addEq,.str (ascii "a"),.comma,.word "get",
    .lb,.word "log",.addEq,.str (ascii "b"),.rb,.lp,.rp,.lc,.rc,.comma,
    .lb,.word "log",.addEq,.str (ascii "c"),.rb,.colon,.word "log",.addEq,.str (ascii "d"),
    .comma,.word "set",.lb,.word "log",.addEq,.str (ascii "e"),.rb,.lp,
    .word "a",.rp,.lc,.rc,.rc,.semi] t
  let (v,t) ← textToken (← take [.word "log",.comma] (← same t))
  pure (v,← endCheck t)

def finalAccess (t : Tokens) : Option (List Nat) := do
  let t ← take [.word "obj",.eq,.lc,.word "get",.lb,.word "a",.eq,.str (ascii "hey"),
    .rb,.lp,.rp,.lc,.word "return"] t
  let t ← take [.number 1,.semi,.rc,.comma,.word "get",.lb,.word "a",.eq,.lc,.word "b",
    .colon,.number 4,.rc,.dot,.word "b",.rb,.lp,.rp,.lc,.word "return"] (← tight t)
  let t ← take [.number 2,.semi,.rc,.comma,.word "set",.lb,regex,.dot,.word "source",
    .rb,.lp,.word "a",.rp,.lc,.word "throw"] (← tight t)
  let t ← finish (← take [.number 3,.semi,.rc,.rc] (← tight t))
  let (x,t) ← sameNumber [.word "obj",.dot,.word "hey"] t
  let (y,t) ← sameNumber [.word "obj",.lb,.number 4,.rb] t
  let (z,[]) ← expectThrow [.word "obj",.dot,.word "x"] 7 t | none
  pure [x,y,z]

structure Program where
  head : Head
  middle : Middle
  row : Row
  tail : List Text
  textKey : List Nat
  symbolKey : List Nat
  log : Text
  last : List Nat
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (head,t) ← decodeHead ts
  let (middle,t) ← decodeMiddle t
  let (row,t) ← generator t
  let (xs,t) ← SmMethodGrammar.series 25 (← take [.word "expr",.eq,.str (ascii "abc"),.semi] t)
  let (ys,t) ← SmMethodGrammar.series 3 (← take [.word "f1",.eq,.str (ascii "abc"),.semi] t)
  let (a,t) ← pair false t
  let (b,t) ← pair true t
  let (log,t) ← actions t
  pure ⟨head,middle,row,xs ++ ys,a,b,log,← finalAccess t⟩

end JsProof.Test262.SmClassNames
