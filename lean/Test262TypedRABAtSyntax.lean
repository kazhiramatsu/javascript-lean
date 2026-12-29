import Test262IteratorAt
import Test262TypedRABStableRun
import ObjectTypedRelative

/-!
Direct typed at(index). Coercion of the index may resize the receiver's
buffer after length capture. The helper applies Convert to the successful
return value only.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Relative (CheckedAt)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open IteratorAt (Context Shrink)
open IteratorStable (Setup Action Engine Mutation)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (validated)

abbrev Tokens := IteratorAt.Tokens
def lexAll := IteratorAt.lexAll

structure Query where
  view : Name
  relative : Number
  answer : Option Datum
  deriving Repr, Lean.ToExpr

abbrev Tape := IteratorStable.Module Unit Query

inductive Program where
  | actions (tape : Tape)
  | calls (xs : List Shrink)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | helper
  | setup (s : Setup)
  | action (a : Action Query)
  | changed (c : Shrink)
  | close
  deriving Repr, Lean.ToExpr

namespace Read
open IteratorAt.Read (returned expect)

def helper := take [.word "function",.word "TypedArrayAtHelper",.lp,.word "ta",.comma,
  .word "index",.rp,.lc,.word "const",.word "result",.eq,.word "ta",.dot,.word "at",
  .lp,.word "index",.rp,.semi,.word "return",.word "Convert",.lp,.word "result",.rp,
  .semi,.rc]

def call : Reader Name := fun ts => do
  let (x,t) ← name (← take [.word "TypedArrayAtHelper",.lp] ts)
  return (x,← take [.comma] t)

def changed : Reader Piece := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let ((x,fixed),t) ← IteratorSearch.Read.array n t
  let t ← take [.word "let",.word "evil",.eq,.lc,.word "valueOf",.colon,.lp,.rp,.arrow,
    .lc,.word "rab",.dot,.word "resize",.lp] t
  let (k,t) ← nat t
  let (pos,t) ← number (← returned (← take [.rp,.semi] t))
  let t ← IteratorResizeCallback.Read.same (← take [.semi,.rc,.rc,.semi] t)
  let (view,t) ← call t
  guard (view = x)
  let (want,t) ← expect (← take [.word "evil"] t)
  return (.changed ⟨n,fixed,k,pos,want⟩,← take [.rc] t)

def query : Reader Query := fun t => do
  if let some t := take throwing t then
    let (x,t) ← call t
    let (n,t) ← number t
    return (⟨x,n,none⟩,← take [.rp,.semi,.rc,.rp,.semi] t)
  let (x,t) ← call (← IteratorResizeCallback.Read.same t)
  let (n,t) ← number t
  let (ans,t) ← expect t
  return (⟨x,n,some ans⟩,t)

def one : Reader Piece := fun t => do
  if let some t := helper t then return (.helper,t)
  if let some t := take [.rc] t then return (.close,t)
  if let some (.setup s,t) := IteratorAt.Read.setup t then return (.setup s,t)
  if let some (.resize n,t) := IteratorAt.Read.resize t then return (.action (.mutate (.resize n)),t)
  if let some (.write w,t) := IteratorAt.Read.write t then return (.action (.mutate (.fill w)),t)
  if let some (q,t) := query t then return (.action (.observe q),t)
  changed t

def parts : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (x,t) ← one t
    return x::(← parts fuel t)

def calls : List Piece → Option (List Shrink)
  | [] => some []
  | .changed c :: tail => (calls tail).map (c::·)
  | _ => none

def steps : List Piece → Option (List (Action Query))
  | [.close] => some []
  | .action a :: tail => (steps tail).map (a::·)
  | _ => none

end Read

def read (s : String) : Option Piece := do
  let .ok ts := lexAll s | none
  let (x,[]) ← Read.one ts | none
  return x

def grouped : List Piece → Option Program
  | .helper :: .setup s :: rest => do
    let actions ← Read.steps rest
    guard (actions.any IteratorStable.Action.isObservation)
    return .actions ⟨s,[],actions⟩
  | .helper :: rest => do return .calls (← Read.calls rest)
  | _ => none

def parse (ts : Tokens) := (Read.parts 256 ts).bind grouped
end JsProof.Test262.TypedRABAt
