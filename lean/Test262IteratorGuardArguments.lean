import Test262IteratorGuardSyntax

/-!
The call grammar keeps explicit receivers, omissions, reducer seeds,
limited valueOf bodies, and the exact order of log entries. The limit
expression Number.MAX_SAFE_INTEGER + 1 is read as an addition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)

namespace Read
open IteratorPlan.Read (arrow endObject)

def checkedName (allowed : List String) : Reader String := fun t => do
  let (x,t) ← word t
  guard (allowed.contains x)
  return (x,t)

def iteratorName := checkedName ["iter","iterator","closable"]
def generatorName := checkedName ["g","gen"]
def errorName := checkedName ["TypeError","Test262Error","RangeError","ShouldNotGetValueOf"]

def term : Reader Term := fun t => do
  if let some t := take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] t then
    if let some u := take [.plus,.decimal 1] t then return (.maximum true,u)
    return (.maximum false,t)
  let (v,t) ← datum t
  return (.primitive v,t)

def push : Reader Text := fun t => do
  let (s,t) ← text (← take [.word "effects",.dot,.word "push",.lp] t)
  return (s,← take [.rp,.semi] t)

def throwBody : Reader String := fun t => do
  let (x,t) ← errorName (← take [.word "throw",.word "new"] t)
  return (x,← take [.lp,.rp,.semi] t)

def method : Reader ConversionBody := fun t => do
  if let some t := take [.word "get",.word "valueOf",.lp,.rp,.lc] t then
    let (x,t) ← throwBody t
    return (.getError x,← take [.rc] t)
  let t ← take [.word "valueOf"] t
  let t := (take [.colon,.word "function"] t).getD t
  let t ← take [.lp,.rp,.lc] t
  if let some (x,t) := throwBody t then return (.throwError x,← take [.rc] t)
  let (label,t) ← push t
  if let some t := take [.rc] t then return (.log label (.primitive .undef),t)
  let t ← take [.word "return"] t
  if let some t := take [.word "function",.lp,.rp,.lc,.word "return",.lb,.rb,.semi,.rc,.semi,.rc] t then
    return (.logFunction label,t)
  let (v,t) ← term t
  return (.log label v,← take [.semi,.rc] t)

def argument : Reader Argument := fun t => do
  if let some t := take [.word "nonCallable"] t then return (.localObject,t)
  if let some t := take [.lc,.rc] t then return (.plain,t)
  if let some t := take [.lc] t then
    let (b,t) ← method t
    return (.coercible b,← endObject t)
  if let some (b,t) := arrow t then return (.arrow b,t)
  let (v,t) ← term t
  return (.term v,t)

/-- Calls are accepted only on identifiers with explicit local declarations.
The intrinsic receiver form additionally admits the two primitive probes
and the literal with a logging getter. -/
def member : Reader Receiver := fun t => do
  if let some (x,t) := iteratorName t then return (.localVar x,t)
  let (x,t) ← generatorName t
  return (.call x,← take [.lp,.rp] t)

def receiver : Reader Receiver := fun t => do
  if let some t := take [.lc,.word "get",.word "next",.lp,.rp,.lc] t then
    let (label,t) ← push t
    let t ← take [.word "return",.word "function",.lp,.rp,.lc,.word "return",
        .lc,.word "done",.colon,.word "true",.comma,.word "value",.colon,.word "undefined",
        .rc,.semi,.rc,.semi,.rc] t
    return (.logged label,← endObject t)
  if let some (d,t) := datum t then return (.primitive d,t)
  member t

def args (explicit : Bool) (base : Receiver) (m : Method) : Reader Request := fun t => do
  if let some u := take [.rp] t then return (⟨explicit,base,m,none,none⟩,u)
  let t ← if explicit then take [.comma] t else some t
  let (a,t) ← argument t
  if let some u := take [.comma] t then
    guard (decide (m = .reduce))
    let (seed,u) ← argument u
    return (⟨explicit,base,m,some a,some seed⟩,← take [.rp] u)
  return (⟨explicit,base,m,some a,none⟩,← take [.rp] t)

def request : Reader Request := fun t => do
  if let some t := take [.word "Iterator",.dot,.word "prototype",.dot] t then
    let (x,t) ← word t
    let m ← Method.ofName x
    let (b,t) ← receiver (← take [.dot,.word "call",.lp] t)
    args true b m t
  else
    let (b,t) ← member t
    let (x,t) ← word (← take [.dot] t)
    args false b (← Method.ofName x) (← take [.lp] t)

def check : Reader Cmd := fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (x,t) ← errorName t
    let t ← take [.comma,.word "function",.lp,.rp,.lc] t <|> take [.comma,.lp,.rp,.arrow,.lc] t
    let (r,t) ← request t
    return (.check r (some x),← take [.semi,.rc,.rp,.semi] t)
  let (r,t) ← request t
  return (.check r none,← take [.semi] t)
end Read
end JsProof.Test262.IteratorGuard
