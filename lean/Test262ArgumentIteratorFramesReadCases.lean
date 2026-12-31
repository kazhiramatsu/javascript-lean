import Test262ArgumentIteratorFramesExpected

/-! Both the descriptor object and the reference method are checked explicitly. Deletion may follow an initial membership test or a scalar write. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIteratorFrames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open Iteration
open ArgumentIsolation (project nat)
open JsProof.Test262.Runtime (Tokens Lexeme)

def boolEnd (ts : Tokens) : Option (Bool × Tokens) := do
  let (x,t) ← bool ts
  return (x,← take stop t)

def flagOf (k : String) (ts : Tokens) : Option (Bool × Tokens) := do
  boolEnd (← take (same ++ [.word "desc",.dot,.word k,.comma]) ts)

def descOf (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take ([.word "var",.word "desc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "arguments",.comma] ++ sym ++ stop) ts
  let (v,t) ← boolEnd (← take (same ++ [.str (ascii "value"),.word "in",.word "desc",.comma]) t)
  let t ← take (same ++ [.word "desc",.dot,.word "value",.comma] ++ method ++ stop) t
  let (w,t) ← flagOf "writable" t
  let (e,t) ← flagOf "enumerable" t
  let (c,t) ← flagOf "configurable" t
  return (.descriptor ⟨v,w,e,c⟩,t)

def beforeErase (ts : Tokens) : Option (Action × Tokens) := do
  let (v,t) ← boolEnd (← take (same ++ sym ++ [.word "in",.word "arguments",.comma]) ts)
  return (.test v,t)

def hasOf (ts : Tokens) : Option (Query × Tokens) := do
  let (v,t) ← boolEnd (← take (same ++ sym ++ [.word "in",.word "arguments",.comma]) ts)
  return (.has v,t)

def namedOf (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take (same ++ member) ts
  if let ⟨.dot,_⟩::t := t then
    let (s,t) ← text (← take [.word "name",.comma] t)
    return (.title s,← take stop t)
  return (.method,← take ([.comma] ++ method ++ stop) t)

def defineOf (ts : Tokens) : Option (Action × Tokens) := do
  let t ← take ([.word "Object",.dot,.word "defineProperty",.lp,.word "arguments",.comma] ++
    sym ++ [.comma,.lc,.word "value",.colon]) ts
  let (v,t) ← natural t
  let (w,t) ← bool (← take [.comma,.word "writable",.colon] t)
  let (e,t) ← bool (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← bool (← take [.comma,.word "configurable",.colon] t)
  return (.update (.defineSymbol v w e c),← take [.rc,.rp,.semi] t)

end JsProof.Test262.ArgumentIteratorFrames
