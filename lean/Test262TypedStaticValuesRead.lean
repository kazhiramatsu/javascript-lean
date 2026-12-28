import Test262TypedStaticValuesSyntax

/-!
A custom constructor receives exactly one length argument and
delegates to the active concrete typed-array constructor. Integer
and floating helper blocks retain their own initializer lists and
postconditions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)


namespace Read

def custom : Tokens → Option Tokens := fun t => do
  let t ← take (TypedStaticGate.Read.init "called" ++ binding "ctor" ++
    [.word "function",.lp,.word "len",.rp,.lc] ++ same ++
    [.word "arguments",.dot,.word "length",.comma,.decimal 1,.rp,.semi]) t
  let t ← increment "called" t
  take [.word "return",.word "new",.word "TA",.lp,.word "len",.rp,.semi,.rc,.semi] t

def mapper (g : Setup) : Reader Mapper := fun t => do
  let some t := take (binding "mapfn" ++ [.word "function",.lp,.word "kValue",.rp,.lc,
    .word "return",.word "kValue",.word "*"]) t | return (g.mapper,t)
  let .absent := g.mapper | none
  let (x,t) ← datum t
  return (.times x,← take [.semi,.rc,.semi] t)

def source (g : Setup) : Reader Source := fun t => do
  if let some x := g.input then
    if let some t := take [.word "source"] t then return (x,t)
  array g.symbol t

def invoked (g : Setup) (custom : Bool) (m : Mapper) : Reader Source := fun t => do
  let (name,t) ← word (← take [.word "TA",.dot] t)
  let t ← take (if custom then [.dot,.word "call",.lp,.word "ctor",.comma] else [.lp]) t
  if name = "of" then
    let .absent := m | none
    let (xs,t) ← args g.symbol 11 t
    return (.items xs,t)
  guard (name = "from")
  let (input,t) ← source g t
  let t ← take (match m with | .absent => [] | _ => [.comma,.word "mapfn"]) t
  return (input,← take [.rp] t)

def expected : Nat → Nat → Reader Column
  | 0,_,t => some ([],t)
  | n+1,k,t => do
    let (x,t) ← datum (← take (same ++ [.word "result",.lb,.decimal k,.rb,.comma]) t)
    let (xs,t) ← expected n (k+1) (← finish t)
    return (x::xs,t)

def shape (custom : Bool) : Reader Claim := fun t => do
  let (n,t) ← nat (← take (same ++ [.word "result",.dot,.word "length",.comma]) t)
  guard (n ≤ 10)
  let (xs,t) ← expected n 0 (← finish t)
  let t ← finish (← take (same ++ [.word "result",.dot,.word "constructor",.comma,.word "TA"]) t)
  let proto := take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "result",
    .rp,.comma,.word "TA",.dot,.word "prototype",.rp,.semi]) t
  if !custom then
    return (.values xs proto.isSome none,proto.getD t)
  let (count,t) ← nat (← take (same ++ [.word "called",.comma]) (proto.getD t))
  return (.values xs proto.isSome (some count),← finish t)

def outcome (g : Setup) (custom : Bool) (m : Mapper) : Reader (Source × Claim) := fun t => do
  if let some t := take (binding "result") t then
    let (xs,t) ← invoked g custom m t
    let (w,t) ← shape custom (← take [.semi] t)
    return ((xs,w),t)
  guard (!custom)
  let b := take (raises "TypeError") t
  let rest ← b <|> take (raises "Test262Error") t
  let (xs,t) ← invoked g false m rest
  return ((xs,.raises (!b.isSome)),← finish (← take [.semi,.rc] t))

def batch (g : Setup) : Reader Batch := fun t => do
  let ((family,maker),t) ← family t
  let user := custom t
  let (m,t) ← mapper g (user.getD t)
  let ((xs,claim),t) ← outcome g user.isSome m t
  let (group,t) ← close family maker t
  return (⟨group,xs,user.isSome,m,claim⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (g,t) ← Read.setup t
  let (a,t) ← Read.batch g t
  if t.isEmpty then return [a]
  let (b,[]) ← Read.batch g t | none
  return [a,b]
end JsProof.Test262.TypedStaticValues
