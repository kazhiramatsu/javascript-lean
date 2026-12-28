import Test262TypedRABAttemptSyntax

/-!
Use the declared column order for all push operations. Require a resize
attempt in the first callback of each call. The labels for the accumulator
and the post-conversion result are separate lexical bindings.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)

namespace Read
open IteratorAttempt.Read (clear push answer names label items message result)

def attempt (l : Layout) (grow : Bool) : Reader Attempt := fun t => do
  let t ← clear l.columns.names t
  let (op,t) ← word (← take [.word "result",.eq,.word "sample",.dot] t)
  let m ← IteratorResizeCallback.Read.method op
  guard (m.folds = l.fold)
  let (params,t) ← names 4 (← take [.lp,.word "function",.lp] t)
  guard (params == l.columns.params)
  let first := if l.fold then "prevs" else "elements"
  let ⟨.equal true false,_,_⟩::t ← take [.rp,.lc,.word "if",.lp,.word first,.dot,
    .word "length"] t | none
  let (size,t) ← IteratorAttempt.Read.bytes (← take [.decimal 0,.rp,.lc,.word "try",.lc,.word "buffer",
    .dot,.word "resize",.lp] t)
  let (ok,t) ← branch l grow false (← take [.rp,.semi] t)
  let (bad,t) ← branch l grow true (← take [.rc,.word "catch",.lp,.word "_",.rp,.lc] t)
  let (reply,t) ← answer (← push l.columns.names l.columns.params (← take [.rc,.rc] t))
  let t ← take [.rc] t
  let (seed,t) ← if l.fold then do
      let (v,t) ← datum (← take [.comma] t)
      pure (some v,t)
    else some (none,t)
  return (⟨m,size,ok,bad,reply,seed⟩,← take [.rp,.semi] t)

def columns (l : Layout) : List String → Reader (List Vector)
  | [],t => some ([],t)
  | arg::more,t => do
    let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word arg,.comma] t
    let (vec,t) ← if let some t := take [.lb] t then do
        let (xs,t) ← items (some l.marker) 5 t
        pure (Vector.immediate xs,t)
      else do
        let (name,t) ← label l.columns t
        pure (Vector.variableRef name,t)
    let (xs,t) ← columns l more (← message t)
    return (vec::xs,t)

def assertions (l : Layout) : Reader Assertions := fun t => do
  let (xs,t) ← columns l l.columns.names t
  let (want,t) ← result l.forResult t
  return (⟨xs,want⟩,t)

def call (l : Layout) (grow : Bool) : Reader Call := fun t => do
  let (run,t) ← attempt l grow t
  let (checks,t) ← assertions l t
  return (⟨run,checks⟩,t)

def closing := IteratorAttempt.Read.closing

end Read

def parse (ts : Tokens) : Option Program := do
  let (setup,ts) ← Read.setup ts
  let (shrink,ts) ← Read.call setup.layout false ts
  let (grow,ts) ← Read.call setup.layout true ts
  let [] ← Read.closing ts | none
  return ⟨setup,shrink,grow⟩
end JsProof.Test262.TypedRABAttempt
