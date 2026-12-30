import Test262SmSuperSpreadCtor
import Test262SmSuperOnceCall

/-!
One two-variant test function and five calls. Keep each literal independent. Exact bindings distinguish a direct class, an intermediate class, an ordinary function and the same live proxy before and after a handler write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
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

open Objects.Proxies
open SmSuperDispatch (Form)

abbrev lex := SmSuperSpread.lex
abbrev scheme := SmSuperSpread.scheme
abbrev piece := SmSuperSpread.piece

structure Program where
  explicit : Nat
  implicit : Nat
  baseCheck : Nat
  middleCheck : Nat
  functionCheck : Nat
  deriving Lean.ToExpr

def compare := take [.word "assert",.dot,.word "sameValue",.lp]
def params := take [.lp,.word "nt",.comma,.word "one",.rp]
def beginCtor (t : Tokens) := do
  take [.lc] (← params (← take [.lc,.word "constructor"] t))

def init (middle : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "new",.dot,.word "target",.comma,.word "nt",.rp,.semi] (← compare ts)
  let (check,t) ← SmSuperDispatch.number (← take [.word "one",.comma] (← compare t))
  let t ← take [.rp,.semi] t
  if middle then
    let t ← params (← take [.word "super"] t)
    return (check,← take [.semi,.rc] t)
  else
    pure (check,← take [.word "this",.dot,.word "calledBase",.eq,.word "true",.semi,.rc] t)

def observation (ctor value : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← take [.word "let",.word value,.eq,.word "new",.word ctor,.lp,.word ctor,.comma] ts
  let (n,t) ← SmSuperDispatch.number t
  let t ← compare (← take [.rp,.semi] t)
  let t ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word value,.rp,.comma,
    .word ctor,.dot,.word "prototype",.rp,.semi] t
  let t ← take [.word value,.dot,.word "calledBase",.comma,.word "true",.rp,.semi] (← compare t)
  pure (n,t)

def trial (name : String) := take [.word "testBase",.lp,.word name,.rp,.semi]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "testBase",.lp,.word "base",.rp,.lc] ts
  let t ← take [.word "class",.word "instance",.word "extends",.word "base",.lc,
    .word "constructor",.lp,.word "inst",.comma,.word "one",.rp,.lc] t
  let t ← take [.word "super",.lp,.word "inst",.comma,.word "one",.rp,.semi,.rc,.rc] t
  let (a,t) ← observation "instance" "inst" t
  let t ← take [.word "class",.word "defaultInstance",.word "extends",.word "base",.lc,.rc] t
  let (b,t) ← observation "defaultInstance" "defInst" t
  let (c,t) ← init false (← beginCtor (← take [.rc,.word "class",.word "base"] t))
  let t ← trial "base" (← take [.rc] t)
  let t ← take [.word "testBase",.lp,.word "class",.word "extends",.word "base"] t
  let (d,t) ← init true (← beginCtor t)
  let t ← take [.rc,.rp,.semi,.word "function",.word "baseFunc"] t
  let (e,t) ← init false (← take [.lc] (← params t))
  let t ← trial "baseFunc" t
  let t ← take [.word "let",.word "handler",.eq,.lc,.rc,.semi,.word "let",.word "p",.eq,
    .word "new",.word "Proxy",.lp,.word "baseFunc",.comma,.word "handler",.rp,.semi] t
  let t ← trial "p" t
  let t ← take [.word "handler",.dot,.word "construct",.eq,.lp,.word "target",.comma,
    .word "args",.comma,.word "nt",.rp] t
  let t ← take [.arrow,.word "Reflect",.dot,.word "construct",.lp,.word "target",.comma,
    .word "args",.comma,.word "nt",.rp,.semi] (← tight t)
  let [] ← trial "p" t | none
  pure ⟨a,b,c,d,e⟩

end JsProof.Test262.SmSuperRoute
