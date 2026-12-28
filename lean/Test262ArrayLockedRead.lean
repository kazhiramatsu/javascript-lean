import Test262ArrayLockedSyntax

/-!
Nested forEach calls over factories, derived indices and optional
descriptors. Ordinary assignment and an expected TypeError are
different syntactic forms. Reflect's result is read independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

namespace Read

def each (param : String) : Parts :=
  [.dot,.word "forEach",.lp,.word "function",.lp,.word param,.rp,.lc]
def useFactory : Parts := [.word "entry",.lb,.decimal 1,.rb,.lp,.rp]
def prevent : Parts := fresh "array" ++ [.word "Object",.dot,.word "preventExtensions",.lp] ++
  useFactory ++ [.rp,.semi]
def assign : Parts := [.word "array",.lb,.word "index",.rb,.eq]
def same : Parts := [.word "assert",.dot,.word "sameValue",.lp]
def caught : Parts := [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
  .word "function",.lp,.rp,.lc]
def finish : Parts := [.semi,.rc,.comma,.word "label",.rp,.semi]
def callEnd : Parts := [.rc,.rp,.semi]

def message (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma,.word "label",.plus] t)
  take [.rp,.semi] t

def expected : Reader Datum := fun t => do
  let (v,t) ← datum (← take [.rp,.comma] t)
  return (v,← message t)

def afterwards : Reader Datum := fun t => do
  let t ← message (← take (same ++ [.word "array",.dot,.word "length",.comma,.word "length"]) t)
  expected (← take (same ++ [.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "array",.comma,.word "index"]) t)

def loops : Reader (Nat × Nat) := fun t => do
  let t ← take ([.word "arrayFactories"] ++ each "entry" ++ fresh "length" ++ useFactory ++
    [.dot,.word "length",.semi,.lb,.word "length",.comma,.word "length",.plus]) t
  let (offset,t) ← unsigned t
  let (last,t) ← unsigned (← take [.comma] t)
  return ((offset,last),← take ([.rb] ++ each "index") t)

def makeLabel (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.word "entry",.lb,.decimal 0,.rb,.plus] t)
  take [.plus,.word "index"] t

def assignment : Reader Action := fun t => do
  let t ← makeLabel (← take (fresh "label") t)
  let t ← take ([.semi] ++ prevent) t
  if let some t := take assign t then
    let (v,t) ← datum t
    return (.assign false v,← take [.semi] t)
  if let some t := take (caught ++ assign) t then
    let (v,t) ← datum t
    return (.assign true v,← take finish t)
  let (v,t) ← datum (← take (same ++ [.word "Reflect",.dot,.word "set",.lp,
    .word "array",.comma,.word "index",.comma]) t)
  let (r,t) ← expected t
  return (.reflect v r,t)

def checkFunc (t : Tokens) : Option Tokens := do
  let t ← take ([.word "descriptors"] ++ each "d" ++ prevent ++ fresh "label" ++
    [.word "name",.plus]) t
  let (_,t) ← text t
  let t ← makeLabel (← take [.plus] t)
  let (_,t) ← text (← take [.plus] t)
  let (_,t) ← text (← take [.plus,.word "d",.lb,.decimal 0,.rb,.plus] t)
  take [.semi,.word "defineFn",.lp,.word "array",.comma,.word "index",.comma,.word "d",
    .lb,.decimal 1,.rb,.comma,.word "label",.rp,.semi] t

def invoke : Parts := [.word "check",.lp,.word "function",.lp,.word "array",.comma,
  .word "index",.comma,.word "desc",.comma,.word "label",.rp,.lc]

def define (owner : String) : Parts := [.word owner,.dot,.word "defineProperty",.lp,
  .word "array",.comma,.word "index",.comma,.word "desc"]

def finishCheck (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.rc,.comma] t)
  take [.rp,.semi] t

def read (makers : List Factory) (t : Tokens) : Option Program := do
  if let some t := take (fresh "descriptors" ++ [.lb]) t then
    let (entries,t) ← entries descriptor 9 t
    let ((offset,last),t) ← loops (← take [.word "function",.word "check",.lp,
      .word "defineFn",.comma,.word "name",.rp,.lc] t)
    let (present,t) ← afterwards (← checkFunc t)
    let (result,t) ← expected (← take (callEnd ++ callEnd ++ callEnd ++ [.rc] ++
      invoke ++ same ++ define "Reflect") t)
    let t ← take (invoke ++ caught ++ define "Object" ++ [.rp] ++ finish) (← finishCheck t)
    let [] ← finishCheck t | none
    return ⟨makers,offset,last,.define entries result,present⟩
  let ((offset,last),t) ← loops t
  let (action,t) ← assignment t
  let (present,t) ← afterwards t
  let [] ← take (callEnd ++ callEnd) t | none
  return ⟨makers,offset,last,action,present⟩
end Read

def parse (t : Tokens) : Option Program := do
  let (xs,t) ← Read.entries Read.factory 10 (← take (Read.fresh "arrayFactories" ++ [.lb]) t)
  Read.read xs t
end JsProof.Test262.ArrayLocked
