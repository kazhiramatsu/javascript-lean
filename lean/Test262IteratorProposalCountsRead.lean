import Test262IteratorProposalCountsTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.IteratorProposalCounts
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)
open IteratorProposalValidation (Argument expression objectEnd lines)
open IteratorProposalSteps (assertion)

structure Env where
  iterator : String
  index : String
  extra : List (String × Bool)

def arguments (x : String) : Reader (Argument × Option Argument) := fun ts => do
  let (item,t) ← expression (← consume [.word x,.dot,.word "includes",.lp] ts)
  if let .rp :: r := t then return ((item,none),r)
  if let some rest := consume [.comma,.word "Number",.dot,.word "MAX_SAFE_INTEGER",.rp] t then
    return ((item,some (.constant (.whole false Objects.ArraySearch.limit))),rest)
  let (v,.rp :: r) ← expression (← consume [.comma] t) | none
  return ((item,some v),r)

def inspect (env : Env) : Reader Observation
  | .word x :: .comma :: .number n :: ts => do
    if x == env.index then return (.index n,ts)
    guard (decide (env.extra = [(x,false)]))
    return (.returns n,ts)
  | .word x :: .comma :: .word b :: ts => do
    guard (decide (env.extra = [(x,true)]))
    return (.closed (← bool b),ts)
  | _ => none

def command (env : Env) : Reader Command := fun ts => do
  if let some tail := consume [.word env.index,.eq,.number 0,.semi] ts then return (.reset,tail)
  if let some (e,t) := assertion ts then
    let ((x,y),t) ← arguments env.iterator t
    return (.query ⟨x,y,.throws e⟩,← finish (← consume [.semi,.rc] t))
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp] ts
  if let some ((x,y),.comma :: .word b :: t) := arguments env.iterator t then
    return (.query ⟨x,y,.boolean (← bool b)⟩,← finish t)
  let (obs,t) ← inspect env t
  return (.inspect obs,← finish t)

def commands (env : Env) : Nat → Input → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← command env t
    return c::(← commands env n t)

def decode (ts : Input) : Option Program := do
  let (vars,.word "let" :: .word it :: .eq :: t) ← bindings ts | none
  guard (distinct (it::vars.map Prod.fst))
  let (inc,t) ← body (← consume [.lc,.word "__proto__",.colon,.word "Iterator",
    .dot,.word "prototype",.comma] t)
  guard (vars.contains (inc.name,false))
  let others := vars.filter fun x => x.1 != inc.name
  let (exit,t) ← leaveBody others t
  let (.query q)::tail ← commands ⟨it,inc.name,others⟩ 10 (← objectEnd t) | none
  return ⟨⟨inc.pre,inc.test,inc.number,exit⟩,.query q::tail⟩

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.IteratorProposalCounts
