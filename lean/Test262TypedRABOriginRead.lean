import Test262TypedRABOriginSyntax

/-!
Only complete declarations, checked calls and assertions are
admitted. Arrows and return operands respect line terminators.
The expected result follows each call from the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat)

inductive Command where
  | update (edit : Edit)
  | construct (source : Name) (expected : Option (List Nat))
  deriving Lean.ToExpr, Repr

inductive Piece where
  | classifier
  | runner
  | setup (s : Setup)
  | step (a : Command)
  | close
  deriving Lean.ToExpr, Repr

structure Script where
  setup : Setup
  commands : List Command
  deriving Lean.ToExpr, Repr

namespace Read

def runner (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "AllBigIntMatchedCtorCombinations",.lp,
    .word "test",.rp,.lc] t
  let t ← take pair t
  let t ← take [.word "if",.lp,.word "IsBigIntTypedArray",.lp,.word "new",.word "targetCtor",
    .lp,.rp,.rp,.word "!=", .word "IsBigIntTypedArray",.lp,.word "new",.word "sourceCtor",
    .lp,.rp,.rp,.rp,.lc,.word "continue",.semi,.rc] t
  take [.word "test",.lp,.word "targetCtor",.comma,.word "sourceCtor",.rp,.semi,.rc,.rc,.rc] t

def setup : Reader Setup := fun t => do
  let ⟨.word "=>",_,false⟩ :: t ← take [.word "AllBigIntMatchedCtorCombinations",.lp,.lp,
    .word "targetCtor",.comma,.word "sourceCtor",.rp] t | none
  source (← take [.lc] t)

def constructor : Reader Name := fun t => do
  let (x,t) ← name (← take [.word "new",.word "targetCtor",.lp] t)
  return (x,← take [.rp] t)

def command : Reader Command := fun t => do
  if let some (a,t) := edit t then return (.update a,t)
  if let some t := raise "TypeError" t then
    let (x,t) ← constructor t
    return (.construct x none,← take [.semi,.rc,.rp,.semi] t)
  let (x,t) ← constructor (← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "ToNumbers",.lp] t)
  let (ys,t) ← IteratorRegrow.Read.expect 9 (← take [.rp,.comma,.lb] t)
  return (.construct x (some ys),← take [.rp,.semi] t)

def one : Reader Piece := fun t => do
  if let some t := take [.rc,.rp,.semi] t then return (.close,t)
  if let some t := take classifier t then return (.classifier,t)
  if let some t := runner t then return (.runner,t)
  if let some (s,t) := setup t then return (.setup s,t)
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
  | .classifier :: .runner :: .setup s :: rest => (Read.commands rest).map (Script.mk s)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 256 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedRABOrigin
