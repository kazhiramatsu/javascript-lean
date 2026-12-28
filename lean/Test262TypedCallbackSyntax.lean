import ObjectTypedCallback
import Test262TypedArrayIndexImage
import Test262KeyedScan

/-!
Stable typed receivers in loops over the pinned constructor helper.
An argument factory is selected separately from the numeric element
kind. The callback can retain its argument list, inspect its this
binding, count invocations, compute a new accumulator or throw.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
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

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := KeyedScan.lexAll

def globalId := secondId+1
def errorId := secondId+2
def sinkId := secondId+3

inductive Val where
  | primitive (d : Datum)
  | sample
  | explicitThis
  | implicitThis
  deriving Repr, Lean.ToExpr

def Val.run (strict : Bool) : Val → V
  | .primitive d => .primitive d
  | .sample => target
  | .explicitThis => .object firstId
  | .implicitThis => if strict then .undef else .object globalId

inductive Answer where
  | give (d : Datum)
  | throwTest
  | accumulator (minus big : Bool)
  deriving Repr, Lean.ToExpr

inductive Effect where
  | empty
  | count
  | mark
  | saveThis
  | saveArgs
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Query where
  | count
  | marked
  | result
  | item (index : Nat)
  | logLength
  | thisLength
  | receiver (index : Nat)
  | argLength (index : Nat)
  | arg (index slot : Nat)
  deriving Repr, Lean.ToExpr

structure Check where
  actual : Query
  expected : Val
  deriving Repr, Lean.ToExpr

inductive Exit where
  | normal
  | testError
  | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  method : Method
  extra : Option Val
  thisWidth : Option Nat
  effect : Effect
  answer : Answer
  exit : Exit
  assertions : List Check
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  cells : Column
  calls : List Call
  deriving Repr, Lean.ToExpr

def Program.sample (p : Program) : Sample := ⟨p.family,true,false,false,p.cells⟩

def FamilyZero (kind : Family) : Datum :=
  match kind with
  | .big => .big 0
  | _ => .number .posZero

def original (xs : Column) (i : Nat) : Option V := (atIndex xs i).map .primitive

namespace Read

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩ :: t => if n ≤ 128 then some (n,t) else none
  | _ => none

def method : Reader Method := fun t => do
  let (s,t) ← word (← take [.dot] t)
  let op ← match s with
    | "every" => some Method.every
    | "some" => some .someOf
    | "forEach" => some .forEach
    | "find" => some .find
    | "findIndex" => some .findIndex
    | "findLast" => some .findLast
    | "findLastIndex" => some .findLastIndex
    | "map" => some .map
    | "filter" => some .filter
    | "reduce" => some .reduce
    | "reduceRight" => some .reduceRight
    | _ => none
  return (op,← take [.lp] t)

def family : Reader Family := fun t => do
  let (s,t) ← word t
  let fam ← match s with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return (fam,← take [.lp,.word "function",.lp,.word "TA",.comma,.word "makeCtorArg",.rp,.lc] t)

def binding (x : String) : Parts := [.word "var",.word x,.eq]
def same : Parts := [.word "assert",.dot,.word "sameValue",.lp]
def raises (x : String) : Parts :=
  [.word "assert",.dot,.word "throws",.lp,.word x,.comma,.word "function",.lp,.rp,.lc]
def simple : Parts := [.word "function",.lp,.rp,.lc]
def finish (t : Tokens) : Option Tokens := do
  if let some t := take [.comma] t then
    let (_,t) ← text t
    return ← take [.rp,.semi] t
  take [.rp,.semi] t

def increment (x : String) : Tokens → Option Tokens
  | ⟨.word name,_,_⟩::⟨.word "++",_,false⟩::t =>
    if name = x then take [.semi] t else none
  | _ => none

def ret (acc : Bool) : Reader Answer := fun t => do
  if let some t := take [.rc] t then return (.give .undef,t)
  if let some t := take [.word "throw",.word "new",.word "Test262Error",.lp,
      .rp,.semi,.rc] t then return (.throwTest,t)
  let t ← take [.word "return"] t
  if acc then
    let t ← take [.word "accumulator"] t
    let (m,t) ← match t with
      | ⟨.sign m,_,_⟩ :: t => some (m,t)
      | _ => none
    let (b,t) ← match t with
      | ⟨.decimal 1,_,_⟩ :: t => some (false,t)
      | ⟨.bigint 1,_,_⟩ :: t => some (true,t)
      | _ => none
    return (.accumulator m b,← take [.semi,.rc] t)
  let (d,t) ← datum t
  return (.give d,← take [.semi,.rc] t)

def close (object : Bool) : Reader (Option Val) := fun t => do
  if let some t := take [.rp,.semi] t then return (none,t)
  let t ← take [.comma] t
  if object then
    return (some .explicitThis,← take [.word "thisArg",.rp,.semi] t)
  let (d,t) ← datum t
  return (some (.primitive d),← take [.rp,.semi] t)

def cell (family : Family) : Datum → Option Datum
  | .number n => if family = .numeric then some (.number n) else none
  | .big z => if family = .big then some (.big z) else none
  | .text s => do
    guard (s = [48] ∨ s = [49])
    if family = .big then return .big (if s = [48] then 0 else 1)
    return .number (← NumericText.toNumber s)
  | _ => none

def array (f : Family) : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (d,t) ← datum t
    let x ← cell f d
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← array f n (← take [.comma] t)
    return (x::xs,t)

def create (f : Family) : Reader Column := fun t => do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp] t
  if let some t := take [.lb] t then
    let (xs,t) ← array f 16 t
    return (xs,← take [.rp,.rp] t)
  let (n,t) ← nat t
  return (List.replicate n (FamilyZero f),← take [.rp,.rp] t)

end Read
end JsProof.Test262.TypedCallback
