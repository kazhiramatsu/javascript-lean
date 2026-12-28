import Test262TypedJoinGrowthMemory
import Test262IteratorResizeSyntax

/-!
Keep binding names and call order for both fresh constructors.
The second reader handles the single Int8Array with a side-effect counter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)
open IteratorResize (Region)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

structure Case where
  shape : Shape
  separator : Text
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  fixed : Case
  tracking : Case
  deriving Repr, Lean.ToExpr

namespace Read

open IteratorResize.Read (loop width)

def make : Parts := loop ++ [.word "CreateResizableArrayBuffer",.lp]

def view (fixed : Bool) : String := if fixed then "fixedLength" else "lengthTracking"

def use (fixed : Bool) : Parts := [.word "const",.word (view fixed),.eq,.word "new",
  .word "ctor",.lp,.word "rab"]

def change : Parts := [.word "rab",.dot,.word "resize",.lp]
def hook : Parts := [.rp,.semi,.word "let",.word "evil",.eq,.lc,.word "toString",.colon,.lp,
  .rp,.arrow,.lc] ++ change

def returned : Parts := [.rp,.semi,.word "return"]
def close : Parts := [.semi,.rc,.rc,.semi] ++ same

def one (fixed : Bool) : Reader Case := fun t => do
  let (n,t) ← width (← take make t)
  let (m,t) ← width (← take [.comma] t)
  let t ← take ([.rp,.semi] ++ use fixed) t
  let t ← if fixed then take [.comma,.decimal 0,.comma,.decimal n] t else some t
  let (k,t) ← width (← take hook t)
  let (sep,t) ← text (← take returned t)
  let (expected,t) ← text (← take (close ++ [.word (view fixed),.dot,.word "join",.lp,.word "evil",
    .rp,.comma]) t)
  return (⟨⟨n,m,k,fixed⟩,sep,expected⟩,← take [.rc] (← finish t))

def direct : Parts := [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp]
def counter : Parts := [.rc,.rp,.semi,.word "let",.word "ta",.eq,.word "new",.word "Int8Array",
  .lp,.word "rab",.rp,.semi,.word "let",.word "callCount",.eq,.decimal 0,.semi,.word "let",
  .word "index",.eq,.lc,.word "toString",.lp,.rp,.lc]

def after : Parts := [.word "callCount",.comma,.decimal 0,.rp,.semi,.word "let",.word "r",.eq,
  .word "ta",.dot,.word "join",.lp,.word "index",.rp,.semi] ++ same ++
  [.word "callCount",.comma,.decimal 1,.rp,.semi] ++ same ++ [.word "r",.comma]

def once (t : Tokens) : Option Case := do
  let (n,t) ← nat (← take direct t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← increment "callCount" (← take counter t)
  let (k,t) ← nat (← take change t)
  let (sep,t) ← text (← take returned t)
  let (expected,t) ← text (← take (close ++ after) t)
  let [] ← finish t | none
  return ⟨⟨n,m,k,false⟩,sep,expected⟩

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← Read.one true t
  let (a,[]) ← Read.one false t | none
  return ⟨f,a⟩
end JsProof.Test262.TypedJoinGrowth
