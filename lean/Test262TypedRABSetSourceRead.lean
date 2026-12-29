import Test262TypedRABSetSourceSyntax

/-!
Every assertion is a command over the evolving target. Failure
expectations belong to the individual call within the arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetSource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat)
open TypedRABOrigin (Edit Parts)


inductive Command where
  | update (edit : Edit)
  | transfer (source : Name) (offset : Option Nat) (fails : Bool)
  | check (want : List Nat)
  deriving Lean.ToExpr, Repr

inductive Piece where
  | classifier
  | helper
  | setup (s : Setup)
  | target
  | step (a : Command)
  | close
  deriving Lean.ToExpr, Repr

structure Script where
  setup : Setup
  seed : Nat
  commands : List Command
  deriving Lean.ToExpr, Repr

namespace Read
open TypedRABOrigin.Read (classifier edit raise)

def invoke (fails : Bool) : Reader Command := fun t => do
  let (x,t) ← name (← take [.word "SetNumOrBigInt",.lp,.word "target",.comma] t)
  if let some t := take [.comma] t then
    let (k,t) ← nat t
    return (.transfer x (some k) fails,← take [.rp,.semi] t)
  return (.transfer x none fails,← take [.rp,.semi] t)

def command : Reader Command := fun t => do
  if let some (a,t) := edit t then return (.update a,t)
  if let some t := raise "TypeError" t then
    let (a,t) ← invoke true t
    return (a,← take [.rc,.rp,.semi] t)
  if let some t := take [.word "assert",.dot,.word "compareArray",.lp,
      .word "ToNumbers",.lp,.word "target",.rp,.comma,.lb] t then
    let (ys,t) ← IteratorRegrow.Read.expect 9 t
    return (.check ys,← take [.rp,.semi] t)
  invoke false t

def one : Reader Piece := fun t => do
  if let some t := take [.rc,.rc,.rc] t then return (.close,t)
  if let some t := take classifier t then return (.classifier,t)
  if let some t := helper t then return (.helper,t)
  if let some (s,t) := setup t then return (.setup s,t)
  if let some t := target t then return (.target,t)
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
  | .classifier :: .helper :: .setup s :: .step (.update (.write n)) :: .target :: rest =>
      (Read.commands rest).map (Script.mk s n)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 256 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedRABSetSource
