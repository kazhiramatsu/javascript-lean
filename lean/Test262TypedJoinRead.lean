import Test262TypedJoinSeparator

/-!
The helper accepts one initialized receiver. Dataflow through the local
result variable is confined to a single write and its immediately following
assertion. Empty receivers still perform separator conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoin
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedWindow.lexAll

inductive Row where
  | normal (argument : Separator) (expected : Text)
  | symbol
  | throwing
  deriving Repr, Lean.ToExpr

structure Program where
  input : Input
  rows : List Row
  deriving Repr, Lean.ToExpr

namespace Read

def join : Parts := [.word "sample",.dot,.word "join",.lp]

def method (name : String) : Reader Text := fun t => do
  let (s,t) ← text (← take ([.word name,.colon] ++ simple ++ [.word "return"]) t)
  return (s,← take [.semi,.rc,.rc] t)

def separator : Reader Separator := fun t => do
  if let some t := take [.lc] t then
    if let some t := take [.rc] t then return (.blank,t)
    if let some t := take [.word "toString",.colon,.word "undefined",.comma] t then
      let (s,t) ← method "valueOf" t
      return (.fallback s,t)
    let (s,t) ← method "toString" t
    return (.own s,t)
  let (d,t) ← datum t
  return (.primitive d,t)

def invoke : Reader Separator := fun t => do
  let t ← take join t
  if let some t := take [.rp] t then return (.primitive .undef,t)
  let (a,t) ← separator t
  return (a,← take [.rp] t)

def comparison (a : Separator) : Reader Row := fun t => do
  let (s,t) ← text (← take [.comma] t)
  return (.normal a s,← take [.rp,.semi] t)

def row (variableName : Bool) : Reader Row := fun t => do
  if variableName then
    let (a,t) ← invoke (← take [.word "result",.eq] t)
    return ← comparison a (← take ([.semi] ++ same ++ [.word "result"]) t)
  let (a,t) ← invoke (← take same t)
  comparison a t

def rows (variableName : Bool) : Nat → Tokens → Option (List Row)
  | 0,_ => none
  | n+1,t => do
    if let some [] := TypedSpecies.Read.endAll t then return []
    let (r,t) ← row variableName t
    return r :: (← rows variableName n t)

def normal (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input t
  if let some t := take [.word "var",.word "result",.semi] t then
    return ⟨input,← rows true 18 t⟩
  if let some t := take [.word "var"] t then
    let (first,t) ← row true t
    return ⟨input,first :: (← rows true 18 t)⟩
  return ⟨input,← rows false 18 t⟩

def failure (symbol : Bool) (t : Tokens) : Option Program := do
  let (input,t) ← TypedSpecies.Read.input t
  let error := if symbol then "TypeError" else "Test262Error"
  let x := if symbol then "s" else "obj"
  let t ← take (raises error ++ join ++ [.word x,.rp,.semi,.rc,.rp,.semi]) t
  let [] ← TypedSpecies.Read.endAll t | none
  return ⟨input,[if symbol then .symbol else .throwing]⟩

end Read

def parse (t : Tokens) : Option Program := do
  if let some t := take (binding "s" ++ [.word "Symbol",.lp,.str [],.rp,.semi]) t then
    return ← Read.failure true t
  if let some t := take (TypedSetGate.Read.objects false "obj" "toString") t then
    return ← Read.failure false t
  Read.normal t
end JsProof.Test262.TypedJoin
