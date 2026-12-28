import Test262ArraySparseSyntax

/-!
Reduce and reduceRight share the neighboring-element check, with first
and last positions selected separately from the presence of an initializer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
namespace Read

def nextCondition (t : Tokens) : Option Tokens :=
  match t with
  | ⟨.logical .andOp,_,_⟩::u => some u
  | _ => none

def adjacency (right : Bool) : Parts :=
  if right then [.word "idx",.plus,.decimal 1,.word "<",.word "obj",.dot,.word "length"]
  else [.word "idx",.word ">",.decimal 0]

def initialTest (right : Bool) (t : Tokens) : Option Tokens := do
  let t ← eq3 (← take [.word "idx"] t)
  take (if right then [.word "obj",.dot,.word "length",.minus,.decimal 1] else [.decimal 0]) t

def clause (right boundary : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp] t
  let choice := if boundary then initialTest right t else take (adjacency right) t
  let t ← nextCondition (← choice)
  let t ← eq3 (← take [.word "obj",.lb,.word "idx",.rb] t)
  let t ← nextCondition (← take [.word "curVal"] t)
  let side : Parts := if boundary then [.word "prevVal"]
    else [.word "obj",.lb,.word "idx",if right then .plus else .minus,.decimal 1,.rb]
  let t ← eq3 (← take side t)
  let t ← take [.word (if boundary then "initialValue" else "prevVal"),.rp] t
  take [.word "curVal",.semi,.word "else"] (← returned t)

def seed (supplied : Bool) : Reader (Option Datum) := fun t => do
  if !supplied then return (none,t)
  let (x,t) ← value (← take (binding "initialValue") t)
  return (some x,← take [.semi] t)

def setup (supplied : Bool) : Reader (Input × Option Datum) := fun t => do
  let (xs,t) ← array "arr" t
  guard xs.extra.isNone
  let (d,t) ← seed supplied t
  return ((xs,d),t)

def foldBody (right supplied : Bool) : Reader Bool := fun t => do
  let t ← take (header true) t
  let front := if supplied then clause right true t else some t
  let (b,t) ← returning (← clause right false (← front))
  return (b,← take [.rc] t)

def fold (right : Bool) (t : Tokens) : Option Program := do
  let mark := initBool "bParCorrect" t
  let t := (mark.map Prod.snd).getD t
  let supplied := mark.isSome
  let parsed ← if right && supplied then do
      let (pair,u) ← setup supplied t
      let (fallback,u) ← foldBody right supplied u
      pure (pair,fallback,u)
    else do
      let (fallback,u) ← foldBody right supplied t
      let (pair,u) ← setup supplied u
      pure (pair,fallback,u)
  let (inputs,fallback,t) := parsed
  let (m,t) ← ArrayThis.Read.call (← take (same ++ [.word "arr"]) t)
  guard (decide (m = (if right then Method.reduceRight else Method.reduce)))
  let t ← take (if supplied then [.comma,.word "initialValue"] else []) t
  return ⟨inputs.1,m,.fold (mark.map Prod.fst) inputs.2 right fallback (← result t)⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.arity t <|> Read.identity t <|> Read.fold false t <|> Read.fold true t
end JsProof.Test262.ArraySparse
