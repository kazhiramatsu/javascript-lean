import Test262IteratorResizeSliceReadback

/-!
Read direct borrowed calls and immutable references to saved results.
A declaration consumes its adjacent assertion as one source fragment.
Only writes to the source buffer are permitted.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSavedSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResizeSlice (Input Equal compareValues)
open IteratorStable (Action Part)


abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Use where
  | save | lookup | current
  deriving Repr, Lean.ToExpr, DecidableEq

structure Query where
  use : Use
  view : Name
  want : List Datum
  deriving Repr, Lean.ToExpr

abbrev Piece := Part Unit Query
abbrev Script := IteratorStable.Module Unit Query

namespace Read

def saved : Reader Name := fun t => do
  let (s,t) ← word t
  match s with
  | "fixedLengthSlice" => return (.fixed,t)
  | "fixedLengthWithOffsetSlice" => return (.offset,t)
  | "lengthTrackingSlice" => return (.tracking,t)
  | "lengthTrackingWithOffsetSlice" => return (.trackingOffset,t)
  | _ => none

def copy : Reader Name := fun t => do
  let (x,t) ← name (← take IteratorResizeSlice.Read.header t)
  return (x,← take [.rp] t)

def beginTest (t : Tokens) : Option Tokens := do
  take [.word "ToNumbers",.lp] (← compare t)

def query : Reader Query := fun t => do
  if let some t := take [.word "const"] t then
    let (dest,t) ← saved t
    let (src,t) ← copy (← take [.eq] t)
    let (again,t) ← saved (← beginTest (← take [.semi] t))
    guard (dest = src ∧ again = dest)
    let (want,t) ← IteratorResizeSlice.Read.ending t
    return (⟨.save,src,want⟩,t)
  let t ← beginTest t
  if let some (x,t) := saved t then
    let (want,t) ← IteratorResizeSlice.Read.ending t
    return (⟨.lookup,x,want⟩,t)
  let (x,t) ← copy t
  let (want,t) ← IteratorResizeSlice.Read.ending t
  return (⟨.current,x,want⟩,t)

end Read

def grammar : IteratorStable.Grammar Unit Query := ⟨fun _ => none,Read.query⟩
def parse := grammar.parse
def read := grammar.read

abbrev Expectations := Name → Option (List Datum)

def install {α : Type} (env : Name → Option α) (x : Name) (v : α) :=
  fun y => if y = x then some v else env y

def legal (m : Expectations) : List (Action Query) → Bool
  | [] => true
  | .mutate _::rest => legal m rest
  | .observe q::rest =>
    match q.use with
    | .current => legal m rest
    | .lookup => decide (m q.view = some q.want) && legal m rest
    | .save => (m q.view).isNone && legal (install m q.view q.want) rest
end JsProof.Test262.IteratorSavedSlice
