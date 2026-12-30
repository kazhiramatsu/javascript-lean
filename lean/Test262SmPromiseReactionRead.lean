import Test262SmPromiseReactionRun
import Test262AsyncFromSyncSyntax

/-!
Closed Script grammar. Line terminators are checked after return and throw and before each arrow. The returned iterator factory accepts ASI before its surrounding getter closes. No syntax flag enables dynamic code.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight numberToken textToken finish)

def lex := AsyncFromSync.lexAll

def callback (r : Route) (arg : Nat) (ts : Tokens) : Option Program := do
  let ts ← take [.lp,.rp,.lc] ts
  if let some rest := take [.word "throw"] ts then
    let (n,rest) ← numberToken (← tight rest)
    let [] ← take [.rc,.rp,.semi] (← finish rest) | none
    return .reaction r arg (.raises n)
  let [] ← take [.rc,.rp,.semi] ts | none
  return .reaction r arg .empty

def customTokens : List Lexeme :=
  [.rp,.semi,.word "var",.word "FakeCtor",.eq,.word "function",.lp,.word "exec",.rp,.lc,
    .word "exec",.lp,.word "function",.lp,.rp,.lc,.rc,.comma,.word "function",.lp,.rp,.lc,.rc,
    .rp,.semi,.rc,.semi,.word "Object",.dot,.word "defineProperty",.lp,.word "Promise",.comma,
    .word "Symbol",.dot,.word "species",.comma,.lc,.word "value",.colon,.word "FakeCtor",
    .rc,.rp,.semi,.word "promise",.dot,.word "then",.lp,.word "function"]

def foreignTokens : List Lexeme :=
  [.word "var",.word "global",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,.dot,
    .word "global",.semi,.word "Promise",.dot,.word "prototype",.dot,.word "then",.eq,
    .word "global",.dot,.word "Promise",.dot,.word "prototype",.dot,.word "then",.semi,
    .word "var",.word "p1",.eq,.word "new",.word "Promise",.lp,.word "function",.word "f",
    .lp,.word "r",.rp,.lc,.word "r",.lp]

def all (ts : Tokens) : Option Program := do
  let ts ← take [.word "call",.lp,.word "class",.lc,.word "constructor",.lp,.word "exec",.rp,
    .lc,.word "exec",.lp,.lp,.rp] ts
  let ts ← take [.arrow,.lc,.rc,.comma,.lp,.rp] (← tight ts)
  let ts ← take [.arrow,.lc,.rc,.rp,.semi,.rc,.word "static",.word "resolve",.lp,.rp,.lc,
    .word "return"] (← tight ts)
  let [] ← take [.lc,.word "then",.lp,.rp,.lc,.rc,.rc,.semi,.rc,.rc,.comma,.lb,
    .word "null",.rb,.rp,.semi] (← tight ts) | none
  return .all

def typeCheck (ts : Tokens) : Option (Text × Tokens) := do
  let (name,ts) ← textToken (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",
    .word "this",.comma] ts)
  return (name,← take [.rp,.semi,.word "return"] ts)

def combine (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← numberToken (← take [.word "Promise",.dot,.word name,.lp] ts)
  return (n,← take [.rp,.semi] ts)

def getV (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "emptyIterator",.eq,.lc,.word "next",.lp,.rp,.lc,
    .word "return"] ts
  let ts ← take [.lc,.word "done",.colon,.word "true",.rc,.semi,.rc,.rc,.semi,.word "Object",
    .dot,.word "defineProperty",.lp,.word "Number",.dot,.word "prototype",.comma,.word "Symbol",
    .dot,.word "iterator",.comma,.lc,.word "configurable",.colon,.word "true",.comma,.word "get",
    .lp,.rp,.lc] (← tight ts)
  let (g,ts) ← typeCheck ts
  let (m,ts) ← typeCheck (← take [.word "function",.lp,.rp,.lc] (← tight ts))
  let ts ← take [.word "emptyIterator",.semi,.rc] (← tight ts)
  let ts ← take [.rc,.rc,.rp,.semi] (← finish ts)
  let (a,ts) ← combine "all" ts
  let (b,ts) ← combine "allSettled" ts
  let (c,[]) ← combine "race" ts | none
  return .getV g m a b c

def parse (ts : Tokens) : Option Program := do
  if let some rest := take [.word "var",.word "promise",.eq,.word "Promise",
      .dot,.word "resolve",.lp] ts then
    let (n,rest) ← numberToken rest
    return ← callback .custom n (← take customTokens rest)
  if let some rest := take foreignTokens ts then
    let (n,rest) ← numberToken rest
    return ← callback .borrowed n (← take [.rp,.semi,.rc,.rp,.semi,.word "var",.word "p2",
      .eq,.word "p1",.dot,.word "then",.lp,.word "function",.word "g"] rest)
  if let some rest := take [.word "Promise",.dot,.word "all",.dot] ts then
    return ← all rest
  getV ts

end JsProof.Test262.SmPromiseReaction
