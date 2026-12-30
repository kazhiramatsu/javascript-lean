import Test262SmStrictPutLoop

/-!
Read the complete strict/ordinary assignment sequence and the final Reflect.set plus in test. A second grammar handles a strict call with two expected errors and a final write through an ordinary object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPut
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

structure One where
  rhs : Nat
  expected : Nat
  deriving Repr, Lean.ToExpr

structure Body where
  looseX : One
  looseK : One
  strictX : Nat
  strictK : Nat
  reflected : Nat
  result : Bool
  member : Bool
  deriving Repr, Lean.ToExpr

inductive Program where
  | iteration (items : Elements) (body : Body)
  | invoke (a b : Values.Datum)
  deriving Repr, Lean.ToExpr

def raises := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]

def put (computed : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "value"] ts
  let t ← if computed then take [.lb,.word "key",.rb] t else take [.dot,.word "x"] t
  numberToken (← take [.eq] t)

def loose (computed : Bool) (ts : Tokens) : Option (One × Tokens) := do
  let (n,t) ← put computed (← same ts)
  let (e,t) ← numberToken (← take [.comma] t)
  pure (⟨n,e⟩,← finish (← take [.rp] t))

def strict (computed : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← put computed (← take [SmGeneratorSyntax.directive,.semi] (← raises ts))
  pure (n,← finish (← take [.rc,.rp] (← finish t)))

def reflect (ts : Tokens) : Option (Nat × Bool × Bool × Tokens) := do
  let t ← take [.word "let",.word "target",.eq,.lc,.rc,.semi] ts
  let t ← take [.word "Reflect",.dot,.word "set",.lp,.word "target",.comma,.word "key",.comma]
    (← same t)
  let (n,t) ← numberToken t
  let (a,t) ← booleanToken (← take [.comma,.word "value",.rp,.comma] t)
  let t ← same (← finish (← take [.rp] t))
  let (b,t) ← booleanToken (← take [.word "key",.word "in",.word "target",.comma] t)
  pure (n,a,b,← finish (← take [.rp] t))

def iteration (ts : Tokens) : Option Program := do
  let (items,t) ← elements ts
  let t ← loop (← name "key" t)
  let (d,t) ← loose false t
  let (k,t) ← loose true t
  let (a,t) ← strict false t
  let (b,t) ← strict true t
  let (n,r,m,t) ← reflect t
  let [] ← take [.rc] t | none
  pure (.iteration items ⟨d,k,a,b,n,r,m⟩)

def called := take [.word "strict",.dot,.word "call",.lp]

def missing (ts : Tokens) : Option (Values.Datum × Tokens) := do
  let t ← called (← raises ts)
  let (SmStrictReceiver.Argument.literal d,t) ← SmStrictReceiver.arg t | none
  let t ← finish (← take [.rp] t)
  pure (d,← finish (← take [.rc,.rp] t))

def nullish (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "strict",.lp,.rp,.lc,SmGeneratorSyntax.directive,.semi,
    .word "this",.dot,.word "insert",.eq,.word "function",.lp,.rp,.lc,.word "bar",.lp,.rp,
    .semi,.rc,.semi,.word "function",.word "bar",.lp,.rp,.lc,.rc,.rc] ts
  let (a,t) ← missing t
  let (b,t) ← missing t
  let [] ← finish (← take [.lc,.rc,.rp] (← called t)) | none
  pure (.invoke a b)

def parse (ts : Tokens) : Option Program := iteration ts <|> nullish ts

end JsProof.Test262.SmStrictPut
