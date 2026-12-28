import Test262IteratorAtSyntax

/-!
Compose complete fragments. Only a converting helper may be used with
a series of writes and observations. Closing braces are mandatory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted cells concrete normalize)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open IteratorRegrow (Views)
open IteratorSearch (Edit start update argument)
open KeyedTable.Read (take datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

namespace Read

def one : Reader Piece := fun t => do
  if let some t := take [.rc] t then return (.close,t)
  helper t <|> changed t <|> setup t <|> write t <|> resize t <|> query t

def pieces : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (p,t) ← one t
    return p::(← pieces fuel t)

def scenarios : List Piece → Option (List Shrink)
  | [] => some []
  | .changed c::tail => (scenarios tail).map (c::·)
  | _ => none

def steps : List Piece → Option (List (Action Test))
  | [.close] => some []
  | .check q::tail => (steps tail).map (.observe q::·)
  | .resize n::tail => (steps tail).map (.mutate (.resize n)::·)
  | .write w::tail => (steps tail).map (.mutate (.fill w)::·)
  | _ => none

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (a,[]) ← Read.one ts | none
  return a

def grouped : List Piece → Option Program
  | .helper false :: rest => do return .calls (← Read.scenarios rest)
  | .helper true :: .setup s :: tail => do
    let actions ← Read.steps tail
    guard (actions.any IteratorStable.Action.isObservation)
    return .actions ⟨s,[],actions⟩
  | _ => none

def parse (ts : Tokens) := (Read.pieces 256 ts).bind grouped
end JsProof.Test262.IteratorAt
