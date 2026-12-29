import Test262IteratorResizeEditSyntax

/-!
Typed methods on four coexisting RAB views. Each source fragment
ends in a complete statement, helper or block boundary. The leading
declarations determine which subsequent helper calls are available.
No borrowed Array method is admitted by this reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorStable (Mutation Setup setCell)
open IteratorRegrow (Views)
open IteratorResizeEdit (Mode Context Job)
open KeyedTable.Read (Reader take)
open ForOf.Resize (scalar conversion load)

abbrev Tokens := IteratorResizeEdit.Tokens
def lexAll := IteratorResizeEdit.lexAll

inductive Command where
  | common (a : IteratorResizeEdit.Command)
  | direct (x : Name) (job : Job) (caught : Bool)
  deriving Lean.ToExpr, Repr

def Command.legal (mode : Mode) : Command → Bool
  | .common (.call ..) => false
  | .common a => a.legal mode
  | .direct _ (.copy ..) _ => decide (mode = .copy)
  | .direct _ (.fill ..) _ => decide (mode = .fill)
  | .direct _ .reverse _ => decide (mode = .reverse)

def Command.asserts : Command → Bool
  | .common a => a.asserts
  | .direct _ _ caught => caught

inductive Piece where
  | reader
  | helper
  | setup (s : Setup)
  | linear
  | doubled
  | step (a : Command)
  | close
  deriving Lean.ToExpr, Repr

structure Script where
  context : Context
  commands : List Command
  deriving Lean.ToExpr, Repr

namespace Read
open IteratorResize.Read (nat name width)
open IteratorResizeEdit.Read (reader writer)

def setup : Reader Setup := fun t => do
  let t ← take [.word "CreateResizableArrayBuffer",.lp] (← take IteratorResize.Read.loop t)
  let (n,t) ← width t
  let (limit,t) ← width (← take [.comma] t)
  guard (limit = 8)
  let (vs,t) ← IteratorRegrow.Read.views (← take [.rp,.semi] t)
  return (⟨n,vs⟩,t)

def linear : IteratorResizeEdit.Parts :=
  [.word "const",.word "taWrite",.eq,.word "new",.word "ctor",.lp,.word "rab",.rp,.semi]

def filler (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "TypedArrayFillHelper",.lp,.word "ta",.comma,.word "n",
    .comma,.word "start",.comma,.word "end",.rp,.lc,.word "if",.lp,.word "ta",
    .word "instanceof",.word "BigInt64Array",.word "||",.word "ta",.word "instanceof",
    .word "BigUint64Array",.rp,.lc] t
  let t ← take [.word "ta",.dot,.word "fill",.lp,.word "BigInt",.lp,.word "n",.rp,
    .comma,.word "start",.comma,.word "end",.rp,.semi,.rc,.word "else",.lc] t
  take [.word "ta",.dot,.word "fill",.lp,.word "n",.comma,.word "start",.comma,
    .word "end",.rp,.semi,.rc,.rc] t

def copy : Reader Job := fun t => do
  let (i,t) ← nat t
  let (j,t) ← nat (← take [.comma] t)
  if let some t := take [.comma] t then
    let (k,t) ← nat t
    return (.copy i j (some k),t)
  return (.copy i j none,t)

def call : Reader (Name × Job) := fun t => do
  if let some t := take [.word "TypedArrayFillHelper",.lp] t then
    let (x,t) ← name t
    let (job,t) ← IteratorResizeEdit.Read.fill t
    return ((x,job),← take [.rp] t)
  let (x,t) ← name t
  if let some t := take [.dot,.word "reverse",.lp,.rp] t then return ((x,.reverse),t)
  let (job,t) ← copy (← take [.dot,.word "copyWithin",.lp] t)
  return ((x,job),← take [.rp] t)

def command : Reader Command := fun t => do
  if let some t := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t then
    let ⟨.word "=>",_,false⟩ :: t := t | none
    let block := take [.lc] t
    let ((x,job),t) ← call (block.getD t)
    let t ← if block.isSome then take [.semi,.rc] t else some t
    return (.direct x job true,← take [.rp,.semi] t)
  if let some ((x,job),t) := call t then return (.direct x job false,← take [.semi] t)
  let (a,t) ← IteratorResizeEdit.Read.command t
  if let .call .. := a then none else return (.common a,t)

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some t := take reader t then return (.reader,t)
  if let some t := filler t then return (.helper,t)
  if let some (s,t) := setup t then return (.setup s,t)
  if let some t := take linear t then return (.linear,t)
  if let some t := take writer t then return (.doubled,t)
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
  | .setup s :: .linear :: rest => (Read.commands rest).map (Script.mk ⟨.copy,s⟩)
  | .setup s :: .doubled :: rest => (Read.commands rest).map (Script.mk ⟨.reverse,s⟩)
  | .reader :: .helper :: .setup s :: rest => (Read.commands rest).map (Script.mk ⟨.fill,s⟩)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 256 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedRABBatch
