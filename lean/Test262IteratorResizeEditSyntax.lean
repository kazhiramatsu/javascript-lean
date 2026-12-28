import Test262IteratorResizeEditHelpers

/-!
A command tape over four views of one buffer. Each profile admits
only references to the helper bodies and bindings that were declared.
No evaluation is skipped between adjacent assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


inductive Source where
  | view (x : Name)
  | whole
  | reader
  deriving Lean.ToExpr, Repr

inductive Command where
  | update (m : Mutation)
  | writeData
  | call (x : Name) (job : Job)
  | check (whereFrom : Source) (want : List Datum)
  deriving Lean.ToExpr, Repr

inductive Piece where
  | setup (c : Context)
  | step (a : Command)
  | close
  deriving Lean.ToExpr, Repr

structure Script where
  context : Context
  commands : List Command
  deriving Lean.ToExpr, Repr

def Command.legal (mode : Mode) : Command → Bool
  | .update (.resize _) => true
  | .update (.fill _) | .call _ (.copy ..) | .check (.view _) _ => decide (mode = .copy)
  | .writeData | .call _ .reverse | .check .whole _ => decide (mode = .reverse)
  | .call _ (.fill ..) | .check .reader _ => decide (mode = .fill)

def Command.asserts : Command → Bool
  | .check .. => true
  | _ => false

namespace Read

def observation : Reader Source := fun t => do
  if let some t := take [.word "ReadDataFromBuffer",.lp,.word "rab",.comma,.word "ctor",.rp] t then
    return (.reader,t)
  let t ← take [.word "ToNumbers",.lp] t
  if let some t := take [.word "wholeArrayView",.rp] t then return (.whole,t)
  let (x,t) ← name t
  return (.view x,← take [.rp] t)

def copy : Reader Job := fun t => do
  let (i,t) ← nat (← take [.comma] t)
  let (j,t) ← nat (← take [.comma] t)
  if let some t := take [.comma] t then
    let (k,t) ← nat t
    return (.copy i j (some k),t)
  return (.copy i j none,t)

def fill : Reader Job := fun t => do
  let (v,t) ← nat (← take [.comma] t)
  guard (v < 21)
  if let some t := take [.comma] t then
    let (a,t) ← nat t
    let (b,t) ← nat (← take [.comma] t)
    return (.fill v (some (a,b)),t)
  return (.fill v none,t)

def command : Reader Command := fun t => do
  if let some t := compare t then
    let (view,t) ← observation t
    let (xs,t) ← items 9 (← take [.comma,.lb] t)
    return (.check view xs,← take [.rp,.semi] t)
  if let some t := take [.word "WriteData",.lp,.rp,.semi] t then return (.writeData,t)
  if let some t := take (call "reverse") t then
    let (x,t) ← name t
    return (.call x .reverse,← take [.rp,.semi] t)
  if let some t := take [.word "ArrayCopyWithinHelper",.lp] t then
    let (x,t) ← name t
    let (a,t) ← copy t
    return (.call x a,← take [.rp,.semi] t)
  if let some t := take [.word "ArrayFillHelper",.lp] t then
    let (x,t) ← name t
    let (a,t) ← fill t
    return (.call x a,← take [.rp,.semi] t)
  let (m,t) ← IteratorStable.Read.mutation t
  return (.update m,t)

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some (setup,t) := setup t then return (.setup setup,t)
  let (a,t) ← command t
  return (.step a,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← one t
    return a :: (← parts n t)

def commands : List Piece → Option (List Command)
  | [.close] => some []
  | .step a :: tail => (commands tail).map (a::·)
  | _ => none

end Read

def grouped : List Piece → Option Script
  | .setup c :: rest => (Read.commands rest).map (Script.mk c)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 256 t)

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (p,[]) ← Read.one t | none
  return p
end JsProof.Test262.IteratorResizeEdit
