import Test262TypedCallbackChangeProof
import Test262IteratorStreamSyntax

/-!
Two source forms. A callback writes a neighbouring element before
it is visited, or checks a previously updated element, resets a fixed
index with Reflect.set and writes its own index. Primitive return and
seed values are taken from the source, including explicit undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)


abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Change where
  | adjacent (value expected : Datum)
  | reflect (index : Nat) (value : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  cells : Column
  method : Method
  extra : Option Datum
  up : Bool
  change : Change
  result : Datum
  post : List Step
  deriving Repr, Lean.ToExpr

namespace Read
open TypedCallback (Parts)
open TypedCallback.Read (nat increment itemTest)

def ending (t : Tokens) : Option Unit := do
  let [] ← take [.rc,.comma,.word "null",.comma,.word "null",.comma,.lb,
    .str (ascii "immutable"),.rb,.rp,.semi] t | none
  return ()

def seed (m : Method) : Reader (Option Datum) := fun t => do
  if m.folds then
    let (d,t) ← datum (← take [.comma] t)
    return (some d,← take [.rp,.semi] t)
  return (none,← take [.rp,.semi] t)

def opening (counter : Bool) : Reader Method := fun t => do
  let (m,t) ← method (← take [.word "sample"] t)
  let a := if m.folds then [Atom.word (if counter then "acc" else "a"),.comma] else []
  let v := if counter then "val" else "v"
  let t ← take ([.word "function",.lp] ++ a ++ [.word v,.comma,.word "i",.rp,.lc]) t
  return (m,t)

def condition : Reader Bool := fun t => do
  let t ← take [.word "if",.lp,.word "i"] t
  if let some t := take [.word ">",.decimal 0,.rp,.lc] t then
    return (false,t)
  return (true,← take [.word "<",.word "sample",.dot,.word "length",.minus,
    .decimal 1,.rp,.lc] t)

def neighbour (up : Bool) : Parts :=
  [.word "sample",.lb,.word "i",if up then .plus else .minus,.decimal 1,.rb]

def adjacent (up : Bool) : Reader Change := fun t => do
  let (d,t) ← datum (← take (neighbour up ++ [.eq]) t)
  let (expected,t) ← datum (← take ([.semi,.rc] ++ same ++ [.word "v",.comma]) t)
  return (.adjacent d expected,← finish t)

def setter : Parts :=
  same ++ [.word "Reflect",.dot,.word "set",.lp,.word "sample",.comma]

def success (t : Tokens) : Option Tokens := do
  finish (← take [.rp,.comma,.word "true"] t)

def changed (family : Family) (up : Bool) : Reader Change := fun t => do
  let one := if family = .big then Atom.bigint 1 else .decimal 1
  let t ← take (same ++ neighbour up ++ [.comma,.word "newVal",.minus,one]) t
  let (i,t) ← nat (← take setter (← finish t))
  let (reset,t) ← datum (← take [.comma] t)
  let t ← take ([.rc] ++ setter ++ [.word "i",.comma,.word "newVal"]) (← success t)
  return (.reflect i reset,← increment "newVal" (← success t))

def post : List Check → Option (List Step)
  | [] => some []
  | ⟨.item i,.primitive d⟩::tail => do return .read i d :: (← post tail)
  | _ => none

def body (family : Family) (cells : Column) (counter : Bool) (t : Tokens) : Option Program := do
  let (m,t) ← opening counter t
  let (up,t) ← condition t
  let parser := if counter then changed family up else adjacent up
  let (change,t) ← parser t
  let (.give d,t) ← ret false t | none
  let (extra,t) ← seed m t
  if counter then
    let (tests,t) ← checks (itemTest "sample") 15 t
    ending t
    return ⟨family,cells,m,extra,up,change,d,← post tests⟩
  ending t
  return ⟨family,cells,m,extra,up,change,d,[]⟩

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let (xs,t) ← named f "sample" t
  if let some t := take (binding "newVal") t then
    let (v,t) ← datum t
    guard (v = TypedCallback.FamilyZero f)
    return ← Read.body f xs true (← take [.semi] t)
  Read.body f xs false t
end JsProof.Test262.TypedCallbackChange
