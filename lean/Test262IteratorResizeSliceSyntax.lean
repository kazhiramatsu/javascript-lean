import Test262IteratorSearchConversion
import ObjectArrayEdit

/-!
Borrowed Array.prototype.slice on a fixed or a length-tracking typed
view. The closed callback performs a single resize and returns the
start or end argument, with no other captured effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Query where
  first : Option Number
  want : List Datum
  deriving Repr, Lean.ToExpr

structure Case where
  size : Nat
  fixed : Bool
  writes : Nat
  edit : Edit
  checks : List Query
  finalSize : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def loop (x : Name) : Reader Nat := fun t => do
  if let some t := take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,.word "i",
      .word "<"] t then
    let (n,t) ← nat t
    let t ← take ([.semi,.word "++",.word "i",.rp,.lc,.word x.text,.lb,.word "i",.rb,.eq] ++
      IteratorSearch.Read.use x) t
    return (n,← take [.word "i",.plus,.decimal 1,.rp,.semi,.rc] t)
  return (0,t)

def change : Reader Edit := fun t => do
  let ⟨.word "=>",_,false⟩::t ← take [.word "const",.word "evil",.eq,.lc,
    .word "valueOf",.colon,.lp,.rp] t | none
  let (n,t) ← width (← take [.lc,.word "rab",.dot,.word "resize",.lp] t)
  let ⟨.word "return",_,_⟩::arg::t ← take [.rp,.semi] t | none
  guard (!arg.line)
  let (v,t) ← number (arg::t)
  return (⟨n,v⟩,← take [.semi,.rc,.rc,.semi] t)

def header : List KeyedTable.Read.Atom := [.word "Array",.dot,.word "prototype",.dot,.word "slice",.dot,
  .word "call",.lp]

def ending : Reader (List Datum) := fun t => do
  let (xs,t) ← items 9 (← take [.rp,.comma,.lb] t)
  return (xs,← take [.rp,.semi] t)

def query (x : Name) : Reader Query := fun t => do
  let t ← take ([.word "ToNumbers",.lp] ++ header ++ [.word x.text,.comma]) (← compare t)
  let (k,t) ← match number t with
    | none => pure (none,t)
    | some (v,t) => do pure (some v,← take [.comma] t)
  let (xs,t) ← ending (← take [.word "evil",.rp] t)
  return (⟨k,xs⟩,t)

def tests (x : Name) : Nat → Reader (List Query)
  | 0,t => some ([],t)
  | n+1,t => do
    if let some (q,t) := query x t then
      let (qs,t) ← tests x n t
      return (q::qs,t)
    return ([],t)

def scenario : Reader Case := fun t => do
  let (n,t) ← IteratorSearch.Read.bytesFor "ctors" t
  let ((x,fixed),t) ← IteratorSearch.Read.array n t
  let (count,t) ← loop x t
  let (edit,t) ← change t
  let (qs,t) ← tests x 4 t
  let (size,t) ← width (← take [.word "rab",.dot,.word "byteLength",.comma] (← same t))
  return (⟨n,fixed,count,edit,qs,size⟩,← take [.rp,.semi,.rc] t)

def scripts : Nat → Tokens → Option (List Case)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (c,t) ← scenario t
    return c :: (← scripts n t)

end Read

def parse (t : Tokens) := Read.scripts 8 t

def read (s : String) : Option Case := do
  let .ok t := lexAll s | none
  let (c,[]) ← Read.scenario t | none
  return c
end JsProof.Test262.IteratorResizeSlice
