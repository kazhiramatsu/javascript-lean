import Test262TypedRABSetTargetSyntax

/-!
Each call retains its offset and expected completion. An unsupported
error is never interpreted as a successful assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IteratorResize (Name Region)
open IteratorRegrow (Views)
open IteratorStable (Setup)
open KeyedTable.Read (Reader take Atom)
open IteratorResize.Read (name nat width)
open IteratorRegrow.Read (expect)

namespace Read

def argument : Reader Argument := fun t => do
  if let some t := take [.word "throwingProxy"] t then return (.proxy,t)
  let (xs,t) ← expect 11 (← take [.lb] t)
  return (.array xs,t)

def invoke (result : Expected) : Reader Command := fun t => do
  let (x,t) ← name (← take [.word "SetNumOrBigInt",.lp] t)
  let (arg,t) ← argument (← take [.comma] t)
  if let some t := take [.comma] t then
    let (i,t) ← nat t
    return (.call x arg (some i) result,← take [.rp,.semi] t)
  return (.call x arg none result,← take [.rp,.semi] t)

def command : Reader Command := fun t => do
  if let some t := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,t) ← width t
    return (.resize n,← take [.rp,.semi] t)
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (result,t) ← match t with
      | ⟨.word "TypeError",_,_⟩ :: t => some (Expected.type,t)
      | ⟨.word "RangeError",_,_⟩ :: t => some (Expected.range,t)
      | _ => none
    let ⟨.word "=>",_,false⟩ :: t ← take [.comma,.lp,.rp] t | none
    let (cmd,t) ← invoke result (← take [.lc] t)
    return (cmd,← take [.rc,.rp,.semi] t)
  if let some t := take [.word "assert",.dot,.word "compareArray",.lp,
      .word "ToNumbers",.lp,.word "taFull",.rp,.comma,.lb] t then
    let (ys,t) ← expect 9 t
    return (.check ys,← take [.rp,.semi] t)
  invoke .returns t

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some t := helper t then return (.helper,t)
  if let some (s,t) := setup t then return (.setup s,t)
  if let some t := proxy t then return (.proxy,t)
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
  | .helper :: .setup s :: .proxy :: rest => (Read.commands rest).map (Script.mk s)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 256 t)

def readPiece (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (p,[]) ← Read.one ts | none
  return p
end JsProof.Test262.TypedRABSetTarget
