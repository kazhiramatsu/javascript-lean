import Test262TypedSpeciesCountStore

/-!
Two forms of observer. The forwarding constructor captures arguments
and this. The other constructor closes over a variable assigned a new
size before each independent call. Each result is inspected immediately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesCount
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
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)

abbrev Tokens := Lex.Tokens
def lexAll := TypedSpecies.lexAll

structure Trial where
  size : Nat
  action : Operation
  deriving Repr, Lean.ToExpr

inductive Task where
  | captured (op : Operation) (arity count : Nat)
  | varying (first second : Trial)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Input
  task : Task
  deriving Repr, Lean.ToExpr

namespace Read

def strictEqual : Tokens → Option Tokens
  | ⟨.equal true false,_,_⟩::t => some t
  | _ => none

def callback : Reader Body := fun t => do
  if let some t := take simple t then
    let (.give x,t) ← ret false t | none
    return (.give x,t)
  let t ← take [.word "function",.lp] t
  let (x,t) ← word t
  guard (x == "v" || x == "a")
  let t ← take [.rp,.lc,.word "return",.word x] t
  if let some t := strictEqual t then
    let (d,t) ← datum t
    return (.equal d,← take [.semi,.rc] t)
  let (d,t) ← datum (← take [.plus] t)
  return (.add d,← take [.semi,.rc] t)

def action : Reader Operation := fun t => do
  let (s,t) ← word (← take [.word "sample",.dot] t)
  let t ← take [.lp] t
  if s == "slice" then
    if let some t := take [.rp,.semi] t then return (.slice 0,t)
    let (n,t) ← nat t
    return (.slice n,← take [.rp,.semi] t)
  guard (s == "map" || s == "filter")
  let (fn,t) ← callback t
  return (if s == "map" then .mapping fn else .keeping fn,← take [.rp,.semi] t)

def asserts (what : Parts) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ what ++ [.comma]) t)
  return (n,← finish t)

def measured (t : Tokens) : Option Task := do
  let t ← take (box ++ species ++ [.eq,.word "function",.lp,.word "count",.rp,.lc]) t
  let t ← take [.word "result",.eq,.word "arguments",.semi,.word "ctorThis",.eq,.word "this",
    .semi,.word "return",.word "new",.word "TA",.lp,.word "count",.rp,.semi,.rc,.semi] t
  let (op,t) ← action t
  let (arity,t) ← asserts [.word "result",.dot,.word "length"] t
  let (count,t) ← asserts [.word "result",.lb,.decimal 0,.rb] t
  let t ← finish (← take ([.word "assert",.lp,.word "ctorThis",.word "instanceof"] ++ species) t)
  let [] ← endAll t | none
  return .captured op arity count

def trial : Reader Trial := fun t => do
  let (n,t) ← nat (← take [.word "customCount",.eq] t)
  let (op,t) ← action (← take [.semi,.word "result",.eq] t)
  let t ← take (same ++ [.word "result",.dot,.word "length",.comma,.word "customCount"]) t
  return (⟨n,op⟩,← finish t)

def different (t : Tokens) : Option Task := do
  let t ← take ([.word "var",.word "customCount",.comma,.word "result",.semi] ++ box ++ species ++
    [.eq] ++ simple ++ [.word "return",.word "new",.word "TA",.lp,.word "customCount",.rp,
      .semi,.rc,.semi]) t
  let (first,t) ← trial t
  let (second,t) ← trial t
  let [] ← endAll t | none
  return .varying first second

end Read

def parse (t : Tokens) : Option Program := do
  let (a,t) ← input t
  if let some t := take [.word "var",.word "result",.comma,.word "ctorThis",.semi] t then
    return ⟨a,← Read.measured t⟩
  return ⟨a,← Read.different t⟩

def Trial.check (a : Input) (t : Trial) : Bool :=
  match image a t.action with
  | none => false
  | some xs => decide (xs.length ≤ t.size) && transferable a.family xs

def Task.check (a : Input) : Task → Bool
  | .captured op arity count =>
    match image a op with
    | none => false
    | some xs => decide (arity = 1 ∧ count = xs.length) && transferable a.family xs
  | .varying x y => x.check a && y.check a

def verify (p : Program) := p.source.valid && p.task.check p.source
end JsProof.Test262.TypedSpeciesCount
