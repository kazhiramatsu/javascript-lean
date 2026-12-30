import Test262SmSuperHomeMethod
import Test262SmTargetCallRead

/-!
Read the delayed get trap installation separately from the two prototype changes. The handler bodies, receiver checks and poison traps remain mandatory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperProxyChain
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
open Proxies
abbrev lex := SmTargetCall.lex
def line (xs : List Lexeme) (t : Tokens) := do finish (← take xs t)
def assertion (xs : List Lexeme) (t : Tokens) := do endCheck (← take xs (← same t))
def returned (t : Tokens) := do tight (← take [.word "return"] t)
def thrown (t : Tokens) : Option (Text × Tokens) := do
  let (x,t) ← textToken (← tight (← take [.word "throw"] t))
  pure (x,← take [.rc] (← finish t))

structure Claims where
  sending : Text
  reading : Text
  received : Text
  checked : Text
  rejectRead : Text
  rejectWrite : Text
  deriving Lean.ToExpr

def classes (ts : Tokens) : Option (Text × Text × Tokens) := do
  let t ← take [.rc] (← SmSuperHome.parent "base" ts)
  let t ← line [.word "let",.word "midStaticHandler",.eq,.lc,.rc] t
  let t ← line [.word "let",.word "getterCalled",.comma,.word "setterCalled"] t
  let t ← take [.word "class",.word "mid",.word "extends",.word "new",.word "Proxy",
    .lp,.word "base",.comma,.word "midStaticHandler",.rp,.lc] t
  let t ← method "testSuperInProxy" (← take [.rc] (← superCall (← ctor t)))
  let (arg,t) ← textToken (← take [.word "super",.dot,.word "prop",.eq] t)
  let t ← assertion [.word "setterCalled",.comma,.word "true"] (← finish t)
  let (read,t) ← textToken (← take [.word "super",.dot,.word "prop",.comma] (← same t))
  let t ← assertion [.word "getterCalled",.comma,.word "true"] (← endCheck t)
  let t ← SmSuperHome.child [.word "class",.word "child"] "mid" (← take [.rc,.rc] t)
  let t ← method "testStaticLookups" (← take [.word "static"] t)
  let t ← line [.word "this",.dot,.word "called",.eq,.word "false"] t
  let t ← line [.word "super",.dot,.word "prop"] t
  let t ← assertion [.word "this",.dot,.word "called",.comma,.word "true"] t
  let t ← line [.rc,.rc,.word "let",.word "midInstance",.eq,.word "new",.word "mid",.lp,.rp] t
  pure (arg,read,t)

def attach (head target handler : String) (t : Tokens) :=
  line [.word "Object",.dot,.word "setPrototypeOf",.lp,.word head,.dot,.word "prototype",
    .comma,.word "new",.word "Proxy",.lp,.word target,.dot,.word "prototype",
    .comma,.word handler,.rp,.rp] t

def checkReceiver (name : String) :=
  assertion [.word "receiver",.comma,.word name]

def baseMethods (ts : Tokens) : Option (Text × Text × Tokens) := do
  let t ← take [.word "let",.word "baseHandler",.eq,.lc,.word "get",.lp,.word "target",
    .comma,.word "p",.comma,.word "receiver",.rp,.lc] ts
  let t ← line [.word "getterCalled",.eq,.word "true"] (← checkReceiver "midInstance" t)
  let (read,t) ← textToken (← returned t)
  let t ← take [.rc,.comma,.word "set",.lp,.word "t",.comma,.word "p",.comma,
    .word "val",.comma,.word "receiver",.rp,.lc] (← finish t)
  let (arg,t) ← textToken (← take [.word "val",.comma] (← same (← checkReceiver "midInstance" t)))
  let t ← line [.word "setterCalled",.eq,.word "true"] (← endCheck t)
  let t ← line [.word "true"] (← returned t)
  pure (read,arg,← attach "base" "Object" "baseHandler" (← line [.rc,.rc] t))

def client (ts : Tokens) : Option (Claims × Tokens) := do
  let (sent,read,t) ← classes ts
  let (got,checked,t) ← baseMethods t
  let t ← take [.word "let",.word "childHandler",.eq,.lc] t
  let (a,t) ← thrown (← method "get" t)
  let (b,t) ← thrown (← method "set" (← take [.comma] t))
  let t ← attach "child" "mid" "childHandler" (← line [.rc] t)
  let t ← line [.word "midInstance",.dot,.word "testSuperInProxy",.lp,.rp] t
  let t ← take [.word "function",.word "midGet",.lp,.word "target",.comma,.word "p",
    .comma,.word "receiver",.rp,.lc] t
  let t ← line [.word "receiver",.dot,.word "called",.eq,.word "true"] (← checkReceiver "child" t)
  let t ← line [.rc,.word "midStaticHandler",.dot,.word "get",.eq,.word "midGet"] t
  let t ← line [.word "child",.dot,.word "testStaticLookups",.lp,.rp] t
  pure (⟨sent,read,got,checked,a,b⟩,t)

end JsProof.Test262.SmSuperProxyChain
