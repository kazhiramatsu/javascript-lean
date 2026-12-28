import Test262TypedSetTablesRun

/-!
Table-shaped runs with a retained typed source or an aliased prefix
view of each fresh destination. The factories used for plain, shared
and directly constructed views are distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Roster where
  | ordinary | integers | bigs
  deriving Repr, Lean.ToExpr, DecidableEq

def Roster.family : Roster → Family
  | .bigs => .big
  | .ordinary | .integers => .numeric

def Roster.kinds (half : Bool) : Roster → List Element
  | .integers => [.int8,.uint8,.int16,.uint16,.int32,.uint32]
  | other => other.family.elements half

inductive Policy where
  | mutable | direct | every
  deriving Repr, Lean.ToExpr, DecidableEq

def Policy.visits (flags : Features) : Policy → List Factory
  | .mutable => factories .mutable flags
  | .direct => flags.direct
  | .every => flags.factories

inductive Supply where
  | factory | shared | literal
  deriving Repr, Lean.ToExpr, DecidableEq

def Supply.select (f : Factory) : Supply → Factory
  | .factory => f
  | .shared | .literal => .passthrough

inductive Choice where
  | selected | otherFloat | otherBig | int32 | int64
  deriving Repr, Lean.ToExpr, DecidableEq

def Choice.choose (e : Element) : Choice → Element
  | .selected => e
  | .otherFloat => if e = .float32 then .float64 else .float32
  | .otherBig => if e = .bigInt64 then .bigUint64 else .bigInt64
  | .int32 => .int32
  | .int64 => .bigInt64

inductive Source where
  | slice
  | fixed (origin : Supply) (kind : Choice) (cells : Column)
  deriving Repr, Lean.ToExpr

structure Entry where
  chosen : Supply
  initial : Column
  count : Nat
  offset : Nat
  expected : Column
  deriving Repr, Lean.ToExpr

structure Batch where
  source : Source
  rows : List Entry
  deriving Repr, Lean.ToExpr

structure Program where
  roster : Roster
  policy : Policy
  groups : List Batch
  deriving Repr, Lean.ToExpr

namespace Read

def views : Parts := binding "int_views" ++ [.lb,.word "Int8Array",.comma,.word "Uint8Array",
  .comma,.word "Int16Array",.comma,.word "Uint16Array",.comma,.word "Int32Array",.comma,
  .word "Uint32Array",.rb,.semi]

def helper : Reader (Roster × Bool) := fun t => do
  let filtered := take views t
  let (name,t) ← word (filtered.getD t)
  let roster ← match name with
    | "testWithTypedArrayConstructors" =>
      some (if filtered.isSome then Roster.integers else .ordinary)
    | "testWithBigIntTypedArrayConstructors" => if filtered.isNone then some .bigs else none
    | _ => none
  let t ← take [.lp,.word "function",.lp,.word "TA"] t
  let make := take [.comma,.word "makeCtorArg"] t
  return ((roster,make.isSome),← take [.rp,.lc] (make.getD t))

def endOf (roster : Roster) (policy : Policy) : Parts :=
  let names := if roster = .integers then ([.word "int_views"] : Parts) else ([.word "null"] : Parts)
  let tail : Parts := match policy with
    | .mutable => [.comma,.word "null",.comma,.lb,.str (ascii "immutable"),.rb]
    | .direct => [.comma,.lb,.str (ascii "passthrough"),.rb]
    | .every => []
  [.rc,.comma] ++ names ++ tail ++ [.rp,.semi]

def sample : Parts := [.word "var",.word "sample",.comma,.word "result",.semi]
def prefixDecl (shared : Bool) : Parts := [.word "var",.word "sample",.comma,
  .word "src",.comma,.word "result"] ++
    (if shared then [.comma,.word "sab"] else []) ++ [.semi]

def result : Reader (Nat × Column) := fun t => do
  let t ← take [.word "result",.eq,.word "sample",.dot,.word "set",.lp,.word "src",.comma] t
  let (i,t) ← nat t
  let t ← take [.rp,.semi,.word "assert",.lp,.word "compareArray",.lp,.word "sample",.comma,.lb] t
  let (expected,t) ← TypedSetGate.Read.literal 11 t
  let (_,t) ← text (← take [.rp,.comma] t)
  let t ← take ([.plus,.word "sample",.rp,.semi] ++ same ++ [.word "result",.comma,.word "undefined"]) t
  return ((i,expected),← finish t)

def buffer (name ctor : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word name,.eq,.word "new",.word "SharedArrayBuffer",.lp] t)
  guard (n ≤ 10)
  return (n,← take [.word "*",.word ctor,.dot,.word "BYTES_PER_ELEMENT",.rp,.semi] t)

def shared (k : Family) (id ctor buffer : String) (n : Nat) : Reader Column := fun t => do
  let t ← take [.word id,.eq,.word "new",.word ctor,.lp,.word buffer,.rp,.semi] t
  let rec fill : Nat → Nat → Reader Column
    | _,0,t => some ([],t)
    | i,n+1,t => do
      let t ← take [.word id,.lb,.decimal i,.rb,.eq] t
      let (x,t) ← datum t
      let y ← TypedCallback.Read.cell k x
      let (xs,t) ← fill (i+1) n (← take [.semi] t)
      return (y::xs,t)
  fill 0 n t

def aliasCount : Reader Nat := fun t => do
  let t ← take [.word "src",.eq,.word "new",.word "TA",.lp,.word "sample",.dot,
    .word "buffer",.comma,.decimal 0,.comma] t
  let (n,t) ← nat t
  return (n,← take [.rp,.semi] t)

def row (k : Family) (aliasing : Bool) (sab : Option String) : Reader Entry := fun t => do
  let (how,xs,t) ← match sab with
    | none => (TypedSetGate.Read.create k "sample" t).map fun (xs,t) => (Supply.factory,xs,t)
    | some name => (buffer name "TA" t).bind fun (n,t) =>
      (shared k "sample" "TA" name n t).map fun (xs,t) => (.shared,xs,t)
  let (n,t) ← (if aliasing then aliasCount t else some (0,t))
  let ((i,expected),t) ← result t
  return (⟨how,xs,n,i,expected⟩,t)

def entries (k : Family) (aliasing : Bool) (sab : Option String) : Nat → Reader (List Entry)
  | 0,_ => none
  | n+1,t => do
    let some (x,t) := row k aliasing sab t | return ([],t)
    let (xs,t) ← entries k aliasing sab n t
    return (x::xs,t)

def group (k : Family) (origin : Source) (sab : Option String) : Reader Batch := fun t => do
  let aliasing := match origin with | .slice => true | _ => false
  let (cases,t) ← entries k aliasing sab 6 t
  guard (!cases.isEmpty)
  return (⟨origin,cases⟩,t)

end Read
end JsProof.Test262.TypedSetTables
