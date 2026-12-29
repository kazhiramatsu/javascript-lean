import Test262TypedImmutableSetReadRows

/-!
The strictness marker describes the assignment's asserted completion.
A proof must independently check that the effective Script mode agrees.
The two nested loops update only existing writable receiver properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish same)
open Assignments (ascii)

open TypedImmutableGate.Read (head compare construct unchanged onlyImmutable dense)

namespace Read

def item : Reader Text := fun t => do
  let (_,t) ← text (← take [.lb] t)
  let (s,t) ← text (← take [.comma] t)
  return (s,← take [.rb] t)

def held (t : Tokens) : Option Tokens := do
  msg (← take [.word "receiver",.lb,.word "key",.rb,.comma,.word "value"] (← take same t))

def ordinary : Reader Piece := fun t => do
  let (x,t) ← item (← take [.lb] (← take (binding "overrideEntries") t))
  let (y,t) ← item (← take [.comma] t)
  let t ← take [.rb,.semi,.word "for",.lp,.word "var",.word "key",.eq,.decimal 2,.semi] t
  let t ← post (← take [.word "key",.word "<=",.decimal 3,.semi,.word "key"] t)
  let t ← letCell "overrideEntries" "label" 0 (← forRows "overrideEntries" t)
  let t ← letCell "overrideEntries" "value" 1 t
  let t ← msg (← take [.rp,.comma,.word "true"] (← invoke "receiver" t))
  let t ← held (← assignment "receiver" (← take [.rc] (← held t)))
  return (.override [x,y],← take [.rc,.rc] t)

def observation : Reader Piece := fun t => do
  let (xs,t) ← unchanged t
  let t ← take [.word "hasReflectSet",.word "?"] (← take (binding "expectCalls") t)
  let (on,t) ← dense t
  let (off,t) ← dense (← take [.colon] t)
  let t ← compare (← take [.semi] t)
  let t ← finish (← take [.word "calls",.comma,.word "expectCalls"] t)
  return (.finish ⟨xs,on,off⟩,← onlyImmutable t)

def step : Reader Piece := fun t => do
  if let some hit := helper t then return hit
  if let some hit := repr t then return hit
  if let some hit := start t then return hit
  if let some hit := entries t then return hit
  if let some hit := loop t then return hit
  if let some hit := ordinary t then return hit
  observation t

def pieces : Nat → Tokens → Option (List Piece)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (piece,t) ← step t
    return piece :: (← pieces n t)

end Read

def read (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (piece,[]) ← Read.step t | none
  return piece

def grouped : List Piece → Option Program
  | [.helper,.repr,.start xs,.entries false rows,.loop false strict,.finish checks] =>
    some ⟨strict,false,xs,rows,[],checks⟩
  | [.helper,.repr,.start xs,.entries true rows,.loop true strict,.override vs,.finish checks] =>
    some ⟨strict,true,xs,rows,vs,checks⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do grouped (← Read.pieces 7 ts)
end JsProof.Test262.TypedImmutableSet
