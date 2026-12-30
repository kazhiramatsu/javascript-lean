import Test262SmArraySubclassWalk

/-!
Read each declaration, class heritage, for and for-of header, call, field write and prototype assertion. The expected Array.prototype branch is a negative control.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


abbrev lex := SmTargetCall.lex

structure Program where
  ctor : String
  iterations : Nat
  label : Text
  own : Bool
  deriving Lean.ToExpr

def inspector (ctor : String) (ts : Tokens) : Option (String × Bool × Tokens) := do
  let (f,t) ← cls (← take [.word "function"] ts)
  let (param,t) ← cls (← take [.lp] t)
  let (item,t) ← cls (← take [.rp,.lc,.word "for",.lp,.word "let"] t)
  guard (ctor != f && ctor != param && ctor != item && item != param && f != param && f != item)
  let t ← take [.word "of",.word param,.rp,.lc,.word "assert",.dot,.word "sameValue",.lp,
    .word "Object",.dot,.word "getPrototypeOf",.lp,.word item,.rp,.comma] t
  let (own,t) ← if let some after := take [.word ctor] t then pure (true,after)
    else do pure (false,← take [.word "Array"] t)
  let t ← finish (← take [.dot,.word "prototype",.rp] t)
  pure (f,own,← take [.rc,.rc] t)

def append (target ctor : String) (t : Tokens) : Option Tokens := do
  finish (← take [.word target,.dot,.word "push",.lp,.word "new",.word ctor,.lp,.number 1,.rp,.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (c,t) ← cls (← take [.word "class"] ts)
  let (f,own,t) ← inspector c (← take [.word "extends",.word "Array",.lc,.rc] t)
  let (a,t) ← cls (← take [.word "var"] t)
  guard (a != c && a != f)
  let t ← finish (← take [.eq,.lb,.rb] t)
  let (i,t) ← cls (← take [.word "for",.lp,.word "var"] t)
  guard (i != c && i != a && i != f)
  let (n,t) ← number (← take [.eq,.number 0,.semi,.word i,SmStrictRebind.less] t)
  let t ← append a c (← take [.increment,.rp] (← tight (← take [.semi,.word i] t)))
  let inspect := fun t => do finish (← take [.word f,.lp,.word a,.rp] t)
  let (label,t) ← textToken (← take [.word a,.lb,.number 0,.rb,.dot,.word "nonIndexedProp",.eq]
    (← inspect t))
  let [] ← inspect (← append a c (← finish t)) | none
  pure ⟨c,n,label,own⟩

end JsProof.Test262.SmArraySubclass
