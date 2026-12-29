import Test262TypedRange

/-!
The failure site may be a fresh Symbol or an ordinary object with
a throwing valueOf. A distinct Error in a later argument observes
an attempt to convert it before the earlier Test262Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

abbrev Tokens := Lex.Tokens
def lexAll := TypedRange.lexAll

structure Program where
  family : Family
  cells : Column
  request : Request
  expectTest : Bool
  deriving Repr, Lean.ToExpr

def primary := 3
def later := 4

namespace Read

structure Binding where
  name : String
  symbol : Bool
  second : Bool

def object (name : String) := binding name ++ [.lc,.word "valueOf",.colon] ++ simple ++
  [.word "throw",.word "new"]

def laterError : Tokens → Option Tokens := fun t => do
  let (_,t) ← text (← take (object "err" ++ [.word "Error",.lp]) t)
  take [.rp,.semi,.rc,.rc,.semi] t

def source : Reader Binding := fun t => do
  let (x,_) ← word (← take [.word "var"] t)
  guard (x = "s" ∨ x = "o" ∨ x = "o1" ∨ x = "start" ∨ x = "end" ∨ x = "obj")
  if let some t := take (binding x ++ [.word "Symbol",.lp]) t then
    let t ← take [.decimal 1] t <|> take [.str (ascii "1")] t
    return (⟨x,true,false⟩,← take [.rp,.semi] t)
  let t ← take (object x ++ [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi]) t
  if let some t := laterError t then return (⟨x,false,true⟩,t)
  return (⟨x,false,false⟩,t)

def setup : Reader (Family × Column × Binding) := fun t => do
  if let some (k,t) := TypedCallback.Read.family t then
    if let some (src,t) := source t then
      let (xs,t) ← TypedSetGate.Read.create k "sample" (← take [.word "var"] t)
      return ((k,xs,src),t)
    let (xs,t) ← TypedSetGate.Read.create k "sample" (← take [.word "var"] t)
    let (src,t) ← source t
    return ((k,xs,src),t)
  let (src,t) ← source t
  let (k,t) ← TypedCallback.Read.family t
  let (xs,t) ← TypedSetGate.Read.create k "sample" (← take [.word "var"] t)
  return ((k,xs,src),t)

def one (env : Binding) : Reader V := fun t => do
  if let some t := take [.word env.name] t then
    return (if env.symbol then .symbol TypedSetGate.Id.symbol else .object primary,t)
  if let some t := take [.word "err"] t then
    guard env.second
    return (.object later,t)
  TypedRange.Read.primitive t

def extra (env : Binding) : Reader V := fun t => do
  if let some t := take [.comma] t then one env t else return (.undef,t)

def invocation (env : Binding) : Reader Request := fun t => do
  let (name,t) ← word (← take [.word "sample",.dot] t)
  let (x,t) ← one env (← take [.lp] t)
  let (a,t) ← extra env t
  let (b,t) ← extra env t
  let t ← take [.rp,.semi,.rc,.rp,.semi] t
  match name with
  | "copyWithin" => return (.copyWithin x a b,t)
  | "fill" => return (.fill x a b,t)
  | _ => none

end Read

def parse (t : Tokens) : Option Program := do
  let ((k,xs,b),t) ← Read.setup t
  let (test,t) ← if let some t := take (raises "Test262Error") t then some (true,t)
    else do pure (false,← take (raises "TypeError") t)
  let (q,t) ← Read.invocation b t
  let [] ← take TypedSetGate.Read.endOf t | none
  return ⟨k,xs,q,test⟩
end JsProof.Test262.TypedRangeGate
