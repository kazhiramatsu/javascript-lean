import Test262PromiseDictionaryRejection

/-!
Preserve data vs accessor descriptors, the proxy trap, constructor and caller in the source. All arrow-free function bodies are parsed completely; return and throw must have an operand on the same line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant Expect)
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseDictionary.lexAll

inductive Site where
  | finalResolve | read | descriptor | callResolve | getResolve | callThen | getThen | keys
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  op : Variant
  site : Site
  expected : Expect
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take sameLine)
open PromiseDictionary.Read (startAsync onReject invoke call)
open GeneratorMeta (ascii)

def poison (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.lp,.rp,.lc,.word "throw"] ts
  guard (sameLine ts)
  take [.word "error",.semi,.rc] ts

def custom (ts : Tokens) : Option (Site × Tokens) := do
  let ts ← take [.word "function",.word "Constructor",.lp,.word "executor",.rp,.lc,
    .word "return"] ts
  guard (sameLine ts)
  let ts ← take [.word "new",.word "Promise",.lp,.word "function",.lp,.word "_",
    .comma,.word "reject",.rp,.lc,.word "executor",.lp] ts
  let ts ← take [.comma,.word "reject",.rp,.semi,.rc,.rp,.semi,.rc] (← poison ts)
  let ts ← take [.word "Constructor",.dot,.word "resolve",.eq,
    .word "Promise",.dot,.word "resolve",.semi] ts
  return (.finalResolve,ts)

def field (ts : Tokens) : Option (Site × Tokens) := do
  let ts ← take [.word "var",.word "input",.eq,.lc,.rc,.semi,.word "Object",.dot,
    .word "defineProperty",.lp,.word "input",.comma,.str (ascii "key"),.comma,.lc] ts
  let ts ← take [.word "enumerable",.colon,.word "true",.comma,.word "configurable",
    .colon,.word "true",.comma,.word "get",.colon] ts
  return (.read,← take [.rc,.rp,.semi] (← poison ts))

def proxy (ts : Tokens) : Option (Site × Tokens) := do
  let ts ← take [.word "var",.word "input",.eq,.word "new",.word "Proxy",.lp,.lc] ts
  let (site,ts) ← if let some ts := take [.rc,.comma,.lc,.word "ownKeys",.colon] ts
    then some (Site.keys,ts)
    else (take [.word "key",.colon,.number 1,.rc,
      .comma,.lc,.word "getOwnPropertyDescriptor",.colon] ts).map (fun t => (Site.descriptor,t))
  return (site,← take [.rc,.rp,.semi] (← poison ts))

def resolve (ts : Tokens) : Option (Site × Tokens) := do
  if let some ts := take [.word "Promise",.dot,.word "resolve",.eq] ts then
    return (.callResolve,← take [.semi] (← poison ts))
  let ts ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "Promise",
    .comma,.str (ascii "resolve"),.comma,.lc,.word "get",.colon] ts
  return (.getResolve,← take [.rc,.rp,.semi] (← poison ts))

def chain (ts : Tokens) : Option (Site × Tokens) := do
  let ts ← take [.word "var",.word "promise",.eq,.word "new",.word "Promise",.lp,
    .word "function",.lp,.rp,.lc,.rc,.rp,.semi] ts
  let ⟨.word k,_⟩::ts ← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "promise",.comma,.str (ascii "then"),.comma,.lc] ts | none
  let site ← match k with
    | "value" => some Site.callThen
    | "get" => some Site.getThen
    | _ => none
  return (site,← take [.rc,.rp,.semi] (← poison (← take [.colon] ts)))

def launch (site : Site) (ts : Tokens) : Option (Variant × Tokens) := do
  if let .finalResolve := site then
    let (op,t) ← call ts
    return (op,← take [.word "Constructor",.comma,.lc,.rc] t)
  let (op,t) ← invoke ts
  let t ← match site with
    | .callResolve | .getResolve => take [.lc,.word "key",.colon,.number 1,.rc] t
    | .callThen | .getThen => take [.lc,.word "key",.colon,.word "promise",.rc] t
    | .read | .descriptor | .keys => take [.word "input"] t
    | _ => none
  return (op,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let ts ← PromiseDictionary.Read.declareError ts
  let (site,t) ← Read.custom ts <|> Read.field ts <|> Read.proxy ts <|> Read.resolve ts <|> Read.chain ts
  let (op,t) ← Read.launch site (← PromiseDictionary.Read.startAsync t)
  return ⟨op,site,← PromiseDictionary.Read.onReject t⟩
end JsProof.Test262.PromiseDictionaryAbrupt
