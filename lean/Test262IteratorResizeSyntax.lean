import Test262IteratorResizeTrace

/-!
Direct Array.prototype methods and the script-defined forwarding
function are distinguished. A region's name must be the same at the
constructor and the call. Byte arguments use the loop variable's width.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)
open KeyedTable.Read (take word text Reader Atom)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorIndexed.lexAll

inductive Name where
  | fixed | offset | tracking | trackingOffset
  deriving Repr, Lean.ToExpr, DecidableEq

def Name.index : Name → Nat
  | .fixed => 0
  | .offset => 1
  | .tracking => 2
  | .trackingOffset => 3

def Name.text : Name → String
  | .fixed => "fixedLength"
  | .offset => "fixedLengthWithOffset"
  | .tracking => "lengthTracking"
  | .trackingOffset => "lengthTrackingWithOffset"

structure Site where
  name : Name
  region : Region
  deriving Repr, Lean.ToExpr

inductive Expected where
  | raises
  | rows (vs : List Row)
  deriving Repr, Lean.ToExpr

structure Case where
  src : Site
  kind : Kind
  change : Change
  wanted : Expected
  deriving Repr, Lean.ToExpr

structure Program where
  cases : List Case
  deriving Repr, Lean.ToExpr

namespace Read

def nat : Reader Nat
  | ⟨.decimal n,_,_⟩ :: ts => if n ≤ 4096 then some (n,ts) else none
  | _ => none

def width : Reader Nat := fun ts => do
  let (n,ts) ← nat ts
  if let some ts := take [.word "*",.word "ctor",.dot,.word "BYTES_PER_ELEMENT"] ts then
    return (n,ts)
  guard (n = 0)
  return (0,ts)

def name : Reader Name := fun t => do
  let (s,t) ← word t
  match s with
  | "fixedLength" => return (.fixed,t)
  | "fixedLengthWithOffset" => return (.offset,t)
  | "lengthTracking" => return (.tracking,t)
  | "lengthTrackingWithOffset" => return (.trackingOffset,t)
  | _ => none

def site : Reader Site := fun ts => do
  let (x,ts) ← name (← take [.word "const"] ts)
  let (offset,ts) ← width (← take [.eq,.word "new",.word "ctor",.lp,.word "rab",.comma] ts)
  if let some ts := take [.comma] ts then
    let (n,ts) ← nat ts
    return (⟨x,⟨offset,some n⟩⟩,← take [.rp,.semi] ts)
  return (⟨x,⟨offset,none⟩⟩,← take [.rp,.semi] ts)

def loop : List KeyedTable.Read.Atom := [.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",
  .rp,.lc,.word "const",.word "rab",.eq]

def helper : List KeyedTable.Read.Atom :=
  [.word "function",.word "ArrayEntriesHelper",.lp,.word "ta",.rp,.lc,
    .word "return",.word "Array",.dot,.word "prototype",.dot,.word "entries",
    .dot,.word "call",.lp,.word "ta",.rp,.semi,.rc]

def throwing : List KeyedTable.Read.Atom :=
  [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp,.arrow,.lc]

def borrow (entries : Bool) : Reader (Name × Kind) := fun ts => do
  if entries then
    let (x,ts) ← name (← take [.word "ArrayEntriesHelper",.lp] ts)
    return ((x,.entry),← take [.rp] ts)
  let (op,ts) ← word (← take [.word "Array",.dot,.word "prototype",.dot] ts)
  let (x,ts) ← name (← take [.dot,.word "call",.lp] ts)
  let ts ← take [.rp] ts
  match op with
  | "keys" => return ((x,.key),ts)
  | "values" => return ((x,.value),ts)
  | _ => none

def item : Reader Row := fun t => do
  if let some t := take [.lb] t then
    let (i,t) ← nat t
    let (x,t) ← nat (← take [.comma] t)
    return (.pair i x,← take [.rb] t)
  let (x,t) ← nat t
  return (.item x,t)

def list : Nat → Reader (List Row)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← item t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list fuel (← take [.comma] t)
    return (x :: xs,t)

def wanted (raises : Bool) : Reader Expected := fun t => do
  if raises then return (.raises,← take [.word "null"] t)
  let (xs,t) ← list 9 (← take [.lb] t)
  return (.rows xs,t)

def scenario (entries : Bool) : Reader Case := fun t => do
  let (s,t) ← site (← take [.word "CreateRabForTest",.lp,.word "ctor",.rp,.semi] (← take loop t))
  let (raises,t) := match take throwing t with
    | some t => (true,t)
    | none => (false,t)
  let ((x,k),t) ← borrow entries (← take [.word "TestIterationAndResize",.lp] t)
  guard (x = s.name)
  let (exp,t) ← wanted raises (← take [.comma] t)
  let (after,t) ← nat (← take [.comma,.word "rab",.comma] t)
  let (size,t) ← width (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let t ← if raises then take [.rc,.rp,.semi] t else some t
  return (⟨s,k,⟨after,size⟩,exp⟩,← take [.rc] t)

def casesFor (entries : Bool) : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (c,t) ← scenario entries t
    return c :: (← casesFor entries fuel t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (entries,t) := match take Read.helper ts with
    | some rest => (true,rest)
    | none => (false,ts)
  let all ← Read.casesFor entries 8 t
  guard (!all.isEmpty)
  return ⟨all⟩
end JsProof.Test262.IteratorResize
