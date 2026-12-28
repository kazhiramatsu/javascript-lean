import Test262IteratorAttemptBindings

/-!
Read the first-call guard, both arms of try/catch and the ordered
pushes. The branch test uses strict equality. The trailing helper
arguments select exactly one factory, the ordinary passthrough.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open IteratorResizeCallback (State Memory Plan callbackId initial operations)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open Assign (lengthKey indexKey)

open GeneratorMeta (ascii)

namespace Read

def clear : List String → Tokens → Option Tokens
  | [],t => some t
  | name::more,t => do clear more (← take [.word name,.eq,.lb,.rb,.semi] t)

def push : List String → List String → Tokens → Option Tokens
  | [],[],t => some t
  | name::xs,arg::ys,t => do
    push xs ys (← take [.word name,.dot,.word "push",.lp,.word arg,.rp,.semi] t)
  | _,_,_ => none

def bytes : Reader Nat := fun t => do
  if let some t := take [.word "BPE"] t then return (1,t)
  let (size,t) ← nat t
  return (size,← take [.word "*",.word "BPE"] t)

def answer : Reader Answer := fun t => do
  let some t := take [.word "return"] t | return (.back .undef,t)
  if let some t := take [.word "index",.semi] t then return (.index,t)
  let (value,t) ← datum t
  return (.back value,← take [.semi] t)

def attempt (l : Layout) (grow : Bool) : Reader Attempt := fun t => do
  let t ← clear l.names t
  let (op,t) ← word (← take [.word "result",.eq,.word "Array",.dot,.word "prototype",.dot] t)
  let m ← IteratorResizeCallback.Read.method op
  guard (m.folds = l.folded)
  let (params,t) ← names 4 (← take [.dot,.word "call",.lp,.word "sample",.comma,
    .word "function",.lp] t)
  guard (params == l.params)
  let first := if l.folded then "prevs" else "elements"
  let ⟨.equal true false,_,_⟩::t ← take [.rp,.lc,.word "if",.lp,.word first,.dot,
    .word "length"] t | none
  let (size,t) ← bytes (← take [.decimal 0,.rp,.lc,.word "try",.lc,.word "buffer",
    .dot,.word "resize",.lp] t)
  let (ok,t) ← assignments l grow false (← take [.rp,.semi] t)
  let (bad,t) ← assignments l grow true (← take [.rc,.word "catch",.lp,.word "_",.rp,.lc] t)
  let (reply,t) ← answer (← push l.names l.params (← take [.rc,.rc] t))
  let t ← take [.rc] t
  let (seed,t) ← if l.folded then do
      let (v,t) ← datum (← take [.comma] t)
      pure (some v,t)
    else some (none,t)
  return (⟨m,size,ok,bad,reply,seed⟩,← take [.rp,.semi] t)

def label (l : Layout) : Reader String := fun t => do
  let (x,t) ← word t
  guard (l.expected false ++ l.expected true |>.contains x)
  return (x,t)

def vector (l : Layout) : Reader Vector := fun t => do
  if let some t := take [.lb] t then
    let (xs,t) ← items l.markerName 5 t
    return (.immediate xs,t)
  let (name,t) ← label l t
  return (.variableRef name,t)

def message (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] t)
  take [.rp,.semi] t

def compare (l : Layout) (arg : String) : Reader Vector := fun t => do
  let (xs,t) ← vector l (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word arg,.comma] t)
  return (xs,← message t)

def columns (l : Layout) : List String → Reader (List Vector)
  | [],t => some ([],t)
  | arg::more,t => do
    let (x,t) ← compare l arg t
    let (xs,t) ← columns l more t
    return (x::xs,t)

def result (l : Layout) : Reader Check := fun t => do
  if let some (xs,t) := compare l "result" t then return (.list xs,t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.comma] t
  if let some (x,t) := label l t then
    return (.last x,← message (← take [.lb,.word x,.dot,.word "length",.minus,.decimal 1,.rb] t))
  let (v,t) ← datum t
  return (.literal v,← message t)

def assertions (l : Layout) : Reader Assertions := fun t => do
  let (xs,t) ← columns l l.names t
  let (want,t) ← result l t
  return (⟨xs,want⟩,t)

def call (l : Layout) (grow : Bool) : Reader Call := fun t => do
  let (run,t) ← attempt l grow t
  let (checks,t) ← assertions l t
  return (⟨run,checks⟩,t)

def closing := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,ts) ← Read.setup ts
  let (shrink,ts) ← Read.call setup.layout false ts
  let (grow,ts) ← Read.call setup.layout true ts
  let [] ← Read.closing ts | none
  return ⟨setup,shrink,grow⟩
end JsProof.Test262.IteratorAttempt
