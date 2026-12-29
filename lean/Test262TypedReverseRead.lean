import Test262TypedReverseIdentity
import Test262TypedReverseAlias

/-!
Read the complete direct-factory Script. Keep the allocation size, empty-view
claim and all expected values in the proposal checked by the kernel.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Area where
  | identity | views
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Body where
  | identity (empty : Nat)
  | views (actions : Plan)
  deriving Repr, Lean.ToExpr

structure Program where
  bytes : Nat
  family : Family
  body : Body
  deriving Repr, Lean.ToExpr

namespace Read
open TypedCtorProto.Read (ending)

def start : Reader (Nat × Family) := fun t => do
  let (n,t) ← nat (← take (binding "buffer" ++ [.word "new",.word "ArrayBuffer",.lp]) t)
  let (name,t) ← word (← take [.rp,.semi] t)
  let f ← match name with
    | "testWithTypedArrayConstructors" => some Family.numeric
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | _ => none
  return ((n,f),← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t)

def create : Parts := [.word "new",.word "TA",.lp,.word "buffer",.comma,.decimal 0]
def reverse (x : String) : Parts := [.word x,.dot,.word "reverse",.lp,.rp,.semi]

def claims (t : Tokens) : Option Tokens := do
  let t ← finish (← take ([.word "result",.eq] ++ reverse "sample" ++ same ++
    [.word "result",.comma,.word "sample"]) t)
  let t ← finish (← take (same ++ [.word "sample",.dot,.word "buffer",.comma,.word "buffer"]) t)
  take (same ++ [.word "sample",.dot,.word "length",.comma]) t

def identity (t : Tokens) : Option Body := do
  let t ← take ([.word "var",.word "sample",.comma,.word "result",.comma,.word "expectedLength",
    .semi,.word "sample",.eq] ++ create ++ [.rp,.semi,.word "expectedLength",.eq,.word "sample",
    .dot,.word "length",.semi]) t
  let t ← finish (← take [.word "expectedLength"] (← claims t))
  let (last,t) ← nat (← claims (← take ([.word "sample",.eq] ++ create ++
    [.comma,.decimal 0,.rp,.semi]) t))
  let [] ← take ending (← finish t) | none
  return .identity last

def assignment (name : String) (i : Nat) : Reader Datum := fun t => do
  let (x,t) ← datum (← take [.word name,.lb,.decimal i,.rb,.eq] t)
  return (x,← take [.semi] t)

def values : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← datum t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← values n (← take [.comma] t)
    return (x::xs,t)

def compare (name : String) : Reader Column := fun t => do
  let (xs,t) ← values 5 (← take [.word "assert",.lp,.word "compareArray",.lp,
    .word name,.comma,.lb] t)
  return (xs,← take [.rp,.rp,.semi] t)

def turn (long : Bool) : Reader Turn := fun t => do
  let (a,t) ← assignment "sample" 0 t
  let (b,t) ← assignment "sample" 1 t
  let (c,t) ← assignment "sample" 2 t
  let (d,t) ← assignment "sample" 3 t
  let (last,t) ← assignment "other" 4 t
  let (left,t) ← compare (if long then "other" else "sample")
    (← take (reverse (if long then "other" else "sample")) t)
  let (right,t) ← compare (if long then "sample" else "other") t
  return (⟨[a,b,c,d],last,if long then right else left,if long then left else right⟩,t)

def finite (v : String) (n : Nat) := binding v ++ create ++ [.comma,.decimal n,.rp,.semi]

def views (t : Tokens) : Option Body := do
  let (a,t) ← turn false (← take (finite "sample" 4 ++ finite "other" 5) t)
  let (b,t) ← turn true t
  let [] ← take ending t | none
  return .views ⟨a,b⟩

end Read

def parse (area : Area) (ts : Tokens) : Option Program := do
  let ((n,f),t) ← Read.start ts
  let body ← if area = .identity then Read.identity t else Read.views t
  return ⟨n,f,body⟩
end JsProof.Test262.TypedReverse
