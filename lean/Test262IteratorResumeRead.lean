import Test262IteratorResumeSyntax

/-!
Direct overrides use object literal methods, the first suspension,
and a re-entrant return method. The second entry form re-enters from
a class method or a yielding generator's mapper. Postfix updates
require a single token without a preceding line break.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

namespace Read
open IteratorPlan.Read (endObject)

def failure (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.word "throw",.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi] t

def next : Reader Body := fun t => do
  let t ← take [.word "next",.lp,.rp,.lc] t
  if let some u := failure t then return (.fail,← take [.rc] u)
  let (v,t) ← datum (← take [.word "return",.lc,.word "value",.colon] t)
  return (.emit v,← take [.comma,.word "done",.colon,.word "false",.rc,.semi,.rc] t)

def source (name : String) : Reader Underlying := fun t => do
  let (n,t) ← next (← take [.word "var",.word name,.eq,.lc] t)
  if let some u := endObject t then return (⟨n,none⟩,← take [.semi] u)
  let t ← take [.comma,.word "return",.lp,.rp,.lc,.word "returnCallCount",
    .word "+=",.decimal 1,.semi] t
  let (query,t) := IteratorPlan.Read.optional (check "it") t
  let t ← take [.word "return",.lc,.rc,.semi,.rc] t
  return (⟨n,some query⟩,← take [.semi] (← endObject t))

def callback : Reader Function := fun t => do
  if let some t := take [.word "function",.lp,.word "v",.rp,.lc,.word "return"] t then
    if let some u := take [.lb,.word "v",.rb,.semi,.rc] t then return (.wrap,u)
    return (.identity,← take [.word "v",.semi,.rc] t)
  let t ← take [.word "function",.lp,.rp,.lc] t
  if let some u := failure t then return (.fail,← take [.rc] u)
  if let some u := take [.word "return",.word "inner",.semi,.rc] t then return (.inner,u)
  let (v,t) ← datum (← take [.word "return"] t)
  return (.literal v,← take [.semi,.rc] t)

def limit : Reader Datum := fun t => do
  let (v,t) ← datum t
  match v with
  | .number _ | .flag _ | .null => return (v,t)
  | _ => none

def argument (m : Method) : Reader Argument := fun t => do
  match m with
  | .drop | .take =>
    let (v,t) ← limit t
    return (.limit v,t)
  | .map | .filter | .flatMap =>
    let (fn,t) ← callback t
    return (.callback fn,t)
  | _ => none

def zero (x : String) := take [.word "var",.word x,.eq,.decimal 0,.semi]

def direct : Reader Setup := fun t => do
  let (outer,t) ← source "underlying" (← zero "returnCallCount" t)
  let (inner,t) := IteratorPlan.Read.optional (source "inner") t
  let (x,t) ← word (← take [.word "var",.word "it",.eq,.word "Iterator",.dot,
    .word "prototype",.dot] t)
  let m ← Method.ofName x
  let (arg,t) ← argument m (← take [.dot,.word "call",.lp,.word "underlying",.comma] t)
  if let .callback .inner := arg then guard inner.isSome
  return (⟨.direct,outer,inner,m,arg⟩,← take [.rp,.semi] t)

def inc (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word x] t
  let tok::_ := t | none
  guard (!tok.line)
  take [.word "++",.semi] t

def derived : Reader Setup := fun t => do
  let t ← zero "enterCount" t
  let t ← take [.word "class",.word "TestIterator",.word "extends",.word "Iterator",
    .lc,.word "next",.lp,.rp,.lc] t
  let t ← inc "enterCount" t
  let t ← take [.word "iter",.dot,.word "next",.lp,.rp,.semi,.word "return",.lc,
    .word "done",.colon,.word "false",.rc,.semi,.rc,.rc] t
  let (x,t) ← word (← take [.word "var",.word "iter",.eq,.word "new",.word "TestIterator",
    .lp,.rp,.dot] t)
  let m ← Method.ofName x
  guard (decide (m = .drop ∨ m = .take))
  let (n,t) ← limit (← take [.lp] t)
  return (⟨.derived,⟨.reenter,none⟩,none,m,.limit n⟩,← take [.rp,.semi] t)

def generator : Reader Setup := fun t => do
  let t ← zero "loopCount" t
  let t ← take [.word "function",.word "*",.word "g",.lp,.rp,.lc,.word "while",.lp,
    .word "true",.rp,.lc] t
  let t ← inc "loopCount" t
  let t ← zero "enterCount" (← take [.word "yield",.semi,.rc,.rc] t)
  let (fn,t) ← word (← take [.word "function"] t)
  guard (fn == "predicate" || fn == "mapper")
  let t ← inc "enterCount" (← take [.lp,.rp,.lc] t)
  let (x,t) ← word (← take [.word "iter",.dot,.word "next",.lp,.rp,.semi,.rc,
    .word "var",.word "iter",.eq,.word "g",.lp,.rp,.dot] t)
  let m ← Method.ofName x
  guard (decide (m = .map ∨ m = .filter ∨ m = .flatMap))
  return (⟨.generator,⟨.loop,none⟩,none,m,.callback .reenter⟩,← take [.lp,.word fn,.rp,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,t) ← Read.direct ts <|> Read.derived ts <|> Read.generator ts
  let body ← Read.observations (if setup.style = .direct then "it" else "iter") 12 t
  guard (body.any (fun x => match x with | .check _ => true | _ => false))
  return ⟨setup,body⟩
end JsProof.Test262.IteratorResume
