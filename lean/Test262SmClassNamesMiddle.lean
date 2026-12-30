import Test262SmClassNamesHead
import Test262SmClassNamesStorage

/-!
The body parses the poisoned prototype, four families of duplicate properties, Symbol keys, the array of objects, both ordinary indexed layouts and direct eval. Read and compare the two loop bounds independently.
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

def traps (t : Tokens) : Option Tokens := do
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Object",.dot,
    .word "prototype",.comma,.str (ascii "x"),.comma,.lc] t
  let trap := fun field => take [.word field,.colon,.word "function",.lp,.word "x",.rp,.lc,.word "throw"]
  let t ← take [.str (ascii "FAIL"),.semi,.rc,.comma] (← tight (← trap "set" t))
  take [.str (ascii "FAIL"),.semi,.rc,.rc,.rp,.semi] (← tight (← trap "get" t))

def xKey (computed : Bool) := if computed then take [.lb,.str (ascii "x"),.rb] else take [.word "x"]
def sameNumber (expr : List Lexeme) (t : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← number (← take [.comma] (← take expr (← same t)))
  pure (n,← endCheck t)
def xCheck := sameNumber [.word "a",.dot,.word "x"]

def repeated (x y : Bool) (t : Tokens) : Option (Nat × Tokens) := do
  let t ← xKey x (← take [.word "a",.eq,.lc] t)
  let t ← xKey y (← take [.colon,.number 1,.comma] t)
  xCheck (← take [.colon,.number 2,.rc,.semi] t)

def symbols (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "var",.word "unique_sym",.eq,.word "Symbol",.lp,.str (ascii "1"),.rp,
    .comma,.word "registered_sym",.eq,.word "Symbol",.dot,.word "for",.lp,.str (ascii "2"),
    .rp,.semi,.word "a",.eq,.lc,.lb,.word "unique_sym",.rb,.colon] t
  let (a,t) ← number t
  let (b,t) ← number (← take [.comma,.lb,.word "registered_sym",.rb,.colon] t)
  let (u,t) ← expectation .here SmMethodLiteral.uniqueKey .read
    (← take [.word "a",.lb,.word "unique_sym",.rb] (← same (← take [.rc,.semi] t)))
  let (v,t) ← expectation .here SmMethodLiteral.registeredKey .read
    (← take [.word "a",.lb,.word "registered_sym",.rb] (← same t))
  pure ([.define SmMethodLiteral.uniqueKey (.value (num a)),
         .define SmMethodLiteral.registeredKey (.value (num b)),u,v],t)

def loop (i n : Nat) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number i,.semi,.word "i",less,
    .number n,.semi,.word "i"] t
  take [.increment,.rp] (← tight t)

def array (t : Tokens) : Option (List Nat × Tokens) := do
  let t ← loop 0 3 (← take [.word "a",.eq,.lb,.rb,.semi] t)
  let t ← take [.lc,.word "a",.lb,.word "i",.rb,.eq,.lc,.lb,.str stem,.plus,.word "i",
    .rb,.colon,.word "i",.rc,.semi,.rc] t
  let readAt := fun i x => sameNumber [.word "a",.lb,.number i,.rb,.dot,.word x]
  let (a,t) ← readAt 0 "foo0" t
  let (b,t) ← readAt 1 "foo1" t
  let (c,t) ← readAt 2 "foo2" t
  pure ([a,b,c],t)

def elements : Nat → Tokens → Option Tokens
  | 0,t => some t
  | n+1,t => do
    let t ← take [.lb,.increment,.word "i",.rb,.colon,.word "i"] t
    elements n (← if n = 0 then some t else take [.comma] t)

def row (sparse : Bool) (t : Tokens) : Option Tokens := do
  let t ← elements 8 (← take [.word "var",.word "i",.eq,.number 0,.semi,.word "a",.eq,.lc] t)
  let t ← if sparse then take [.comma,.lb,.number 3000,.rb,.colon,.number 2999] t else some t
  let t ← loop 1 9 (← finish (← take [.rc] t))
  endCheck (← take [.word "a",.lb,.word "i",.rb,.comma,.word "i"] (← same t))

def dynamic (t : Tokens) : Option (GeneratedCheck × Tokens) := do
  let (n,t) ← SmMethodLiteral.header (← take [.word "var",.word "code",.eq,
    .str SmMethodLiteral.Generated.literalStart,.semi] t)
  let t ← finish (← take [.word "code",.addEq,.str SmMethodLiteral.Generated.left,.plus,
    .word "i",.plus,.str Eval.right] t)
  let t ← take [.word "code",.addEq,.str Eval.tail,.semi,.word "var",.word "obj",.eq,
    .word "eval",.lp,.word "code",.rp,.semi] t
  let (m,t) ← SmMethodLiteral.header t
  guard (m = n)
  let (v,t) ← textToken (← take [.word "obj",.lb,.str stem,.plus,.word "i",.rb,.comma] (← same t))
  let (w,t) ← textToken (← take [.word "obj",.lb,.str (ascii "bar"),.rb,.comma]
    (← same (← endCheck t)))
  pure (⟨n,v,w⟩,← endCheck t)

structure Middle where
  own : List Nat
  keyPair : Slice
  indices : List Nat
  decimal : List Text
  far : Nat
  generated : GeneratedCheck
  deriving Lean.ToExpr

def decodeMiddle (t : Tokens) : Option (Middle × Tokens) := do
  let t ← xKey true (← begin (← traps t))
  let (x,t) ← xCheck (← take [.colon,.number 0,.rc,.semi] t)
  let (y,t) ← repeated true true t
  let (z,t) ← repeated false true t
  let (w,t) ← repeated true false t
  let (keys,t) ← symbols t
  let (nums,t) ← array t
  let (bad,t) ← SmMethodGrammar.series 8 (← row false t)
  let (far,t) ← sameNumber [.word "a",.lb,.number 3000,.rb] (← row true t)
  let (eval,t) ← dynamic t
  pure (⟨[x,y,z,w],keys,nums,bad,far,eval⟩,t)

end JsProof.Test262.SmClassNames
