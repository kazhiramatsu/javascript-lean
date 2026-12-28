import Test262TypedSpecies

/-!
Collect a sequence of edits followed by attempts to call a method.
No accepted error assertion can consume an empty body. Require both
the order of statements and the exact constructor of the exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesGate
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
open TypedSpecies (Input Memory Edit Site Op Failure Changed Began Complete)
open TypedSpecies.Read (ctor box species define input literal assertion write endAll)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

inductive Cmd where
  | change (edit : Edit)
  | invoke (op : TypedSpecies.Op) (bad : Failure)
  | countMap (expected : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Input
  steps : List Cmd
  deriving Repr, Lean.ToExpr

namespace Read

def setup : List Cmd := [.change (.write .own (.object 3))]

def attempts (name : Option Datum) (site : Site) (localCtor : Bool) :
    Nat → Tokens → Option (List Cmd)
  | 0,_ => none
  | n+1,t => do
    let (e,t) ← write site localCtor t
    let ((op,bad),t) ← assertion name t
    let now := [Cmd.change e,.invoke op bad]
    if let some [] := endAll t then return now
    return now ++ (← attempts name site localCtor n t)

def getter (name : Option Datum) (site : Site) (t : Tokens) : Option (List Cmd) := do
  let t ← define site true t
  let ((op,bad),t) ← assertion name t
  let [] ← endAll t | none
  return [.change (.getter site true),.invoke op bad]

def counted (t : Tokens) : Option (List Cmd) := do
  let t ← define .own true t
  let t ← take (raises "Test262Error" ++ [.word "sample",.dot,.word "map",.lp] ++ simple) t
  let t ← TypedCallback.Read.increment "callCount" t
  let t ← finish (← take [.rc,.rp,.semi,.rc] t)
  let (n,t) ← nat (← take (same ++ [.word "callCount",.comma]) t)
  let [] ← endAll (← finish t) | none
  return [.change (.getter .own true),.countMap n]

def body (name : Option Datum) (t : Tokens) : Option (List Cmd) := do
  if let some t := take (binding "callCount" ++ [.decimal 0,.semi]) t then
    return ← counted t
  if let some t := take (binding "ctor" ++ simple ++ [.rc,.semi]) t then
    let t ← take box t
    return setup ++ (← attempts name .species true 10 t)
  if let some t := take box t then
    if let some rest := getter name .species t then return setup ++ rest
    return setup ++ (← attempts name .species false 10 t)
  if let some cmds := getter name .own t then return cmds
  attempts name .own false 10 t

def script (name : Option Datum) (t : Tokens) : Option Program := do
  let (a,t) ← input t
  return ⟨a,← body name t⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := take (binding "callbackfn") t then
    let (v,t) ← literal t
    return ← Read.script (some v) (← take [.semi] t)
  Read.script none t
end JsProof.Test262.TypedSpeciesGate
