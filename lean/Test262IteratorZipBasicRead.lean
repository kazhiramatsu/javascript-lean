import Test262IteratorZipBasicBody

/-!
Read a finite set of padding expressions and independent
callbacks. Proxy keys are from the pinned helper. The handler's has
trap is syntactically checked but is never used by Get. The generator
owner has a fresh iterator method call for each use.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
namespace Read
open IteratorZip.Read (compare endObj decl body nonLine natural staticMethod)
open KeyedTable.Read (Reader take word Atom text)
open IteratorStream.Read (list commaList)
structure Names where
  generator : Option Nat := none
  pad : Option Padding := none

def numbers : Reader Nat := fun t => do
  let t ← take [.lc,.word "*",.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc,
    .word "var",.word "i",.eq,.decimal 0,.semi,.word "while",.lp,.word "true",.rp,.lc,
    .word "yield"] (← decl "numbers" t)
  let (base,t) ← natural (← nonLine t)
  let t ← KeyedScan.postfixInc (← take [.plus,.word "i"] t)
  let t ← endObj (← take [.semi,.rc,.rc] t)
  return (base,← take [.semi] t)

def stringValue : Reader V := fun t => do
  let (s,t) ← text t
  return (.primitive (.text s),t)

def fillObject : Reader Padding := fun t => do
  let t ← take [.lc,.rc,.semi,.word "for",.lp,.word "var",.word "key",.word "in",
    .word "inputs",.rp,.lc,.word "padding",.lb,.word "key",.rb,.eq] (← decl "padding" t)
  let (v,t) ← stringValue t
  return (.fill v,← take [.semi,.rc] t)

def proxyHeader (t : Tokens) : Option Tokens := do
  let t ← take [.word "padding",.eq,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,
    .word "has",.lp,.word "target",.comma,.word "key",.rp,.lc,.word "return"] t
  take [.word "key",.dot,.word "indexOf",.lp,.str (ascii "_"),.rp,.word "!==",.minus,
    .decimal 1,.semi,.rc,.comma] (← nonLine t)

def proxyBody : Reader Padding := fun t => do
  let t ← take [.word "get",.lp,.word "target",.comma,.word "key",.comma,.word "receiver",
    .rp,.lc,.word "var",.word "split",.eq,.word "key",.dot,.word "split",.lp,.str (ascii "_"),
    .rp,.semi,.word "if",.lp,.word "split",.dot,.word "length",.word "!==",.decimal 2,.rp,
    .word "return"] (← proxyHeader t)
  let t ← take [.word "undefined",.semi,.word "return"] (← nonLine t)
  let (front,t) ← text (← nonLine t)
  let t ← endObj (← take [.plus,.word "split",.lb,.decimal 1,.rb,.semi,.rc] t)
  return (.proxy front,← take [.rp,.semi] t)

def envStep (keyed : Bool) (env : Names) : Reader Names := fun t => do
  if !keyed then
    guard env.generator.isNone
    let (base,t) ← numbers t
    return ({env with generator := some base},t)
  match env.pad with
  | none =>
    let (pad,t) ← fillObject t
    return ({env with pad := some pad},t)
  | some _ =>
    let (pad,t) ← proxyBody t
    return ({env with pad := some pad},t)

def field : Reader (Key × V) := fun t => do
  let (name,t) ← word t
  guard (["prop_0","prop_1","prop_2"].contains name)
  let (v,t) ← stringValue (← take [.colon] t)
  return ((key name,v),t)

def padArg (keyed : Bool) (names : Names) : Reader Padding := fun t => do
  if keyed then
    if let some t := take [.word "padding"] t then return (← names.pad,t)
    let (xs,t) ← commaList field .rc 4 (← take [.lc] t)
    guard (decide (xs.map Prod.fst).Nodup)
    return (.fields xs,t)
  if let some t := take [.word "numbers"] t then return (.numbers (← names.generator),t)
  if let some t := take [.word "Array",.lp,.word "inputs",.dot,.word "length",.rp,.dot,
      .word "fill",.lp] t then
    let (v,t) ← stringValue t
    return (.fill v,← take [.rp] t)
  let (xs,t) ← list stringValue t
  return (.array xs,t)

def optionArg (keyed : Bool) (names : Names) : Reader (Argument × Padding) := fun t => do
  if let some t := take [.word "undefined"] t then return ((.missing,.missing),t)
  let t ← take [.lc] t
  if let some t := take [.rc] t then return ((.empty,.missing),t)
  let (mode,t) ← text (← take [.word "mode",.colon] t)
  if let some t := endObj t then return ((.explicit mode,.missing),t)
  let (p,t) ← padArg keyed names (← take [.comma,.word "padding",.colon] t)
  return ((.explicit mode,p),← endObj t)

def callbackResult (bound : Bool) : Reader Callback := fun t => do
  if let some t := take [.word "undefined"] t then return (.absent,t)
  guard bound
  if let some t := take [.word "idx",.word "==="] t then
    let (n,t) ← natural t
    let (v,t) ← stringValue (← take [.word "?"] t)
    return (.indexed n v,← take [.colon,.word "undefined"] t)
  if let some (v,t) := text t then
    if let some t := take [.plus,.word "idx"] t then return (.label v,t)
    return (.constant (.primitive (.text v)),t)
  let (base,t) ← natural t
  return (.numbers base,← take [.plus,.word "idx"] t)

def closure : Reader Callback := fun t => do
  let t ← take [.comma,.word "function",.lp] t
  let named := take [.word "idx"] t
  let t ← take [.rp,.lc,.word "return"] (named.getD t)
  let (fn,t) ← callbackResult named.isSome (← nonLine t)
  return (fn,← take [.semi,.rc] t)

def invocation (keyed : Bool) (mode : Mode) (env : Names) : Reader Trial := fun t => do
  let ((a,p),t) ← optionArg keyed env (← take [.word "test",.lp] t)
  let (_,t) ← text (← take [.comma] t)
  let (fn,t) ← if mode = .longest then closure t else some (.absent,t)
  return (⟨a,p,fn⟩,← take [.rp,.semi] ((take [.comma] t).getD t))

def actions (keyed : Bool) (mode : Mode) (env : Names) : Nat → Reader (List Trial)
  | 0 => fun _ => none
  | fuel+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    if let some (trial,t) := invocation keyed mode env t then
      let (tail,t) ← actions keyed mode env fuel t
      return (trial::tail,t)
    let (env,t) ← envStep keyed env t
    actions keyed mode env fuel t

end Read

def parse (ts : Tokens) : Option Program := do
  let ((keyed,mode),t) ← Read.header ts
  let (trials,t) ← Read.actions keyed mode {} 14 t
  guard (!trials.isEmpty)
  let name := if keyed then "forEachSequenceCombinationKeyed" else "forEachSequenceCombination"
  let [] ← KeyedTable.Read.take [.word name,.lp,.word "testSequence",.rp,.semi] t | none
  return ⟨keyed,mode,trials⟩
end JsProof.Test262.IteratorZipBasic
