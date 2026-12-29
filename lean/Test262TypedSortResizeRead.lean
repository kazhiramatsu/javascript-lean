import Test262TypedSortResizeSyntax

/-!
Separate the optional caught call from the expected array comparison.
A plain call cannot silently consume the throw assertion that follows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)

namespace Read

def sort : Reader Command := fun t => do
  let caught := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] t
  let t ← match caught with
    | none => some t
    | some rest => do
      let ⟨.word "=>",_,false⟩::rest := rest | none
      take [.lc] rest
  let (x,t) ← name t
  let t ← take [.dot,.word "sort",.lp] t
  let cmp := take [.word "OddBeforeEvenComparison"] t
  let t ← take [.rp,.semi] (cmp.getD t)
  let tail ← if caught.isSome then take [.rc,.rp,.semi] t else some t
  return (.sort x (if cmp.isSome then .oddFirst else .standard) caught.isSome,tail)

def step : Reader Command := fun t => do
  if let some t := take [.word "WriteUnsortedData",.lp,.rp,.semi] t then return (.seed,t)
  if let some t := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,t) ← width t
    return (.resize n,← take [.rp,.semi] t)
  if let some t := IteratorResizeCallback.Read.compare t then
    let t ← take [.word "ToNumbers",.lp,.word "taFull",.rp,.comma,.lb] t
    let (xs,t) ← IteratorResizeCallback.Read.items 9 t
    return (.check xs,← take [.rp,.semi] t)
  sort t

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  if let some (s,t) := setup t then return (.setup s,t)
  if let some item := writer t then return item
  if let some t := comparison t then return (.comparison,t)
  let (a,t) ← step t
  return (.step a,t)

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← one t
    return p :: (← parts fuel t)

def commands : List Piece → Option (List Command)
  | [.close] => some []
  | .step a::ps => (commands ps).map (a::·)
  | _ => none

end Read

def grouped : List Piece → Option Script
  | .setup s :: .writer doubled :: .comparison :: ps =>
    (Read.commands ps).map (Script.mk ⟨s,doubled,true⟩)
  | .setup s :: .writer doubled :: ps =>
    (Read.commands ps).map (Script.mk ⟨s,doubled,false⟩)
  | _ => none

def parse (t : Tokens) : Option Script := do grouped (← Read.parts 128 t)

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (p,[]) ← Read.one t | none
  return p
end JsProof.Test262.TypedSortResize
