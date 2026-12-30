import Test262SmSuperProxyChainRead

/-!
Consume both object-literal bodies including each return expression. Parse each foreign eval argument as a complete indirect Script, separate from the enclosing Script.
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
inductive Task where
  | own
  | inherited
  deriving DecidableEq, Lean.ToExpr

structure Program where
  events : Claims
  first : Text
  second : Text
  secret : Nat
  expected : Nat
  deriving Lean.ToExpr

def member (t : Tokens) := do returned (← method "method" (← take [.lp,.lc] t))
def body (ts : Tokens) : Option (Task × Tokens) := do
  let t ← member ts
  let (task,t) ←
    if (take [.word "this"] t).isSome then do
      let t ← line [.word "this",.dot,.word "__secretProp__"] t
      pure (Task.inherited,t)
    else do
      let t ← line [.word "super",.dot,.word "hasOwnProperty",.lp,.str (ascii "method"),.rp] t
      pure (Task.own,t)
  pure (task,← take [.rc,.rc,.rp] t)

def command (ts : Tokens) : Option Task := do
  let (task,[]) ← body ts | none
  pure task

def decode (s : Text) := (SmStrictSyntax.tokens s).bind command
def Parsed (s : Text) (e : Task) := ∃ ts, SmStrictSyntax.Spelled s ts ∧
  SmStrictSyntax.tokens s = some ts ∧ command ts = some e

theorem decode_iff {s e} : decode s = some e ↔ Parsed s e := by
  constructor
  · intro yes
    obtain ⟨ts,lexed,parsed⟩ := unpack yes
    exact ⟨ts,SmStrictSyntax.spelled lexed,lexed,parsed⟩
  · rintro ⟨_,_,lexed,parsed⟩
    exact repack lexed parsed

def imported (name : String) (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "var",.word name,.eq,.word "g",.dot,.word "eval",.lp] t
  let (source,t) ← textToken t
  pure (source,← line [.rp] t)

def localRead (ts : Tokens) := do
  let t ← take [.word "new",.word "Proxy",.lp] (← same ts)
  let (.own,t) ← body t | none
  endCheck (← take [.comma,.lc,.rc,.rp,.dot,.word "method",.lp,.rp,.comma,.word "true"] t)

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← client ts
  let t ← line [.word "var",.word "g",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global"] (← localRead t)
  let (f,t) ← imported "wrappedSuper" t
  let t ← assertion [.word "wrappedSuper",.dot,.word "method",.lp,.rp,.comma,.word "true"] t
  let (g,t) ← imported "wrappedBase" t
  let (v,t) ← number (← take [.word "var",.word "unwrappedDerived",.eq,.lc,
    .word "__secretProp__",.colon] t)
  let t ← returned (← method "method" (← take [.comma] t))
  let t ← line [.word "super",.dot,.word "method",.lp,.rp] t
  let t ← line [.word "Object",.dot,.word "setPrototypeOf",.lp,.word "unwrappedDerived",
    .comma,.word "wrappedBase",.rp] (← line [.rc,.rc] t)
  let (n,t) ← number (← take [.word "unwrappedDerived",.dot,.word "method",.lp,.rp,.comma] (← same t))
  let [] ← endCheck t | none
  pure ⟨p,f,g,v,n⟩

end JsProof.Test262.SmSuperProxyChain
