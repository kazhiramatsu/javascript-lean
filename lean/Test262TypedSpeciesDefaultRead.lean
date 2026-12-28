import Test262TypedSpeciesDefaultRun

/-!
Source grammar for constructor-level and species-level getters and
an absent property followed by an explicit null override. An inherited
getter additionally participates in two result.constructor Gets.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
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

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

inductive Cmd where
  | setup (edit : Edit)
  | run (op : TypedSpecies.Op)
  | counter (expected : Nat)
  | prototype
  | property (expected : Option V)
  | reset (value : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Input
  steps : List Cmd
  deriving Repr, Lean.ToExpr

namespace Read

def counter : Reader Cmd := fun t => do
  let (n,t) ← nat (← take (same ++ [.word "calls",.comma]) t)
  return (.counter n,← finish t)

def proto (x : String) : Parts :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp,.word x,.rp]

def result : Parts := [.word "result",.dot,.word "constructor"]

def properties : Reader (List Cmd) := fun t => do
  let t ← finish (← take (same ++ proto "result" ++ [.comma] ++ proto "sample") t)
  let t ← take (same ++ result ++ [.comma]) t
  if let some t := take [.word "TA"] t then
    return ([.prototype,.property (some (.object 2))],← finish t)
  let (d,t) ← datum t
  return ([.prototype,.property (some (.primitive d))],← finish t)

def getter (inherited : Bool) (t : Tokens) : Option (List Cmd) := do
  let site := if inherited then Site.inherited else .own
  let t ← define site false (← take [.word "var",.word "result",.semi] t)
  let (op,t) ← TypedSpecies.Read.op none (← take [.word "result",.eq] t)
  let (test,t) ← counter t
  let (props,t) ← properties t
  let cmds := [Cmd.setup (.getter site false),.run op,test] ++ props
  if inherited then
    let (n,t) ← nat (← take [.word "calls",.eq] t)
    let (check,t) ← counter (← take ([.semi] ++ result ++ [.semi]) t)
    let [] ← endPass t | none
    return cmds ++ [.reset n,.property none,check]
  let [] ← endAll t | none
  return cmds

def property (t : Tokens) : Option (List Cmd) := do
  let t ← define .species false (← take box t)
  let (op,t) ← TypedSpecies.Read.op none t
  let (test,t) ← counter t
  let [] ← endAll t | none
  return [.setup (.write .own (.object 3)),.setup (.getter .species false),.run op,test]

def missing (t : Tokens) : Option (List Cmd) := do
  let t ← take ([.word "var",.word "result",.semi] ++ box) t
  let (first,t) ← TypedSpecies.Read.op none (← take [.word "result",.eq] t)
  let (left,t) ← properties t
  let t ← take (species ++ [.eq,.word "null",.semi,.word "result",.eq]) t
  let (second,t) ← TypedSpecies.Read.op none t
  let (right,t) ← properties t
  let [] ← endAll t | none
  return [Cmd.setup (.write .own (.object 3)),.run first] ++ left ++
    [.setup (.write .species (.primitive .null)),.run second] ++ right

def load (direct : Bool) (t : Tokens) : Option Program := do
  let (a,t) ← input t
  if let some t := take (binding "calls" ++ [.decimal 0,.semi]) t then
    if direct then return ⟨a,← getter true t⟩
    if let some xs := getter false t then return ⟨a,xs⟩
    return ⟨a,← property t⟩
  guard (!direct)
  return ⟨a,← missing t⟩

end Read

def parse := Read.load false
end JsProof.Test262.TypedSpeciesDefault
