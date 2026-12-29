import Test262TypedImmutableDefineSyntax

/-!
Recognize each of the four independent bits and all three alternatives
of vx. Both continue statements are mandatory. These clauses prevent
replacement of an attribute already copied from the current descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding same raises)
open TypedImmutableGate.Read (construct onlyImmutable)
namespace Read

def values : Reader Piece := fun t => do
  let (a,t) ← text (← take [.lb] (← take (binding "badValues") t))
  return (.values a,← take [.comma,.minus,.decimal 0,.rb,.semi] t)

def pair (name : String) := take [.lp,.word name,.word "&&",.word (name ++ "x"),.rp]

def guardsFromInner : Reader Piece := fun t => do
  let t ← loops "x" t
  let t ← take [.word "if",.lp,.bang,.word "vx",.word "&&",.bang,.word "cx"] t
  let t ← take [.word "&&",.bang,.word "ex",.word "&&",.bang,.word "wx",
    .rp,.word "continue",.semi] t
  let t ← pair "v" (← take [.word "if",.lp] t)
  let t ← pair "c" (← take [.word "||"] t)
  let t ← pair "e" (← take [.word "||"] t)
  let t ← pair "w" (← take [.word "||"] t)
  return (.guards,← take [.rp,.word "continue",.semi] t)

def opposite (mark field : String) (t : Tokens) : Option Tokens := do
  take [.bang,.word "descriptor",.dot,.word field,.semi] (← assign "badDesc" mark field t)

def changes : Reader Piece := fun t => do
  let t ← assign "badDesc" "vx" "value" (← copied "badDesc" t)
  let t ← take [.word "badValues",.lb,.word "vx",.minus,.decimal 1,.rb,.semi] t
  let t ← opposite "ex" "enumerable" (← opposite "cx" "configurable" t)
  return (.changes,← opposite "wx" "writable" t)

def message (name : String) (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.comma] t)
  take [.plus,.word "reprDesc",.lp,.word name,.rp,.rp,.semi] t

def compare (name : String) (t : Tokens) : Option Tokens := do
  let t ← descriptor (← take [.word "assert",.dot,.word "deepEqual",.lp] t)
  message name (← take [.comma,.word "descriptor"] t)

def define (ctor name : String) := take [.word ctor,.dot,.word "defineProperty",.lp,
  .word "sample",.comma,.str [48],.comma,.word name,.rp]

def reflect (name : String) (bad : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "typeof",.word "Reflect",.word "!==",
    .str (ascii "undefined"),.word "&&"] t
  let t ← take [.word "Reflect",.dot,.word "defineProperty",.rp,.lc] t
  let t ← define "Reflect" name (← take same t)
  let t ← message name (← take [.comma,.word (if bad then "false" else "true")] t)
  take [.rc] (← compare name t)

def obj (name : String) (bad : Bool) (t : Tokens) : Option Tokens := do
  if bad then
    let t ← define "Object" name (← take (raises "TypeError") t)
    return ← message name (← take [.semi,.rc] t)
  take [.semi] (← define "Object" name t)

def closeFour := take [.rc,.rc,.rc,.rc]

def validate (bad : Bool) : Reader Piece := fun t => do
  let name := if bad then "badDesc" else "newDesc"
  let t ← obj name bad (← reflect name bad t)
  let t ← closeFour (← compare name t)
  return (.validate bad,← if bad then closeFour t else some t)

def step : Reader Piece := fun t => do
  if let some hit := repr t then return hit
  if let some hit := start t then return hit
  if let some t := loops "" t then
    if let some t := copied "newDesc" t then return (.copy,t)
    return ← guardsFromInner t
  if let some hit := values t then return hit
  if let some hit := changes t then return hit
  if let some hit := validate false t then return hit
  if let some hit := validate true t then return hit
  return (.close,← onlyImmutable t)

end Read

def read (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  let (piece,[]) ← Read.step t | none
  return piece

def grouped : List Piece → Option Program
  | [.repr,.start source,.copy,.validate false,.values x,.guards,.changes,.validate true,.close] =>
      some ⟨source,x⟩
  | _ => none

def parse (t : Tokens) : Option Program := do
  let (_,t) ← Read.repr t
  let (.start source,t) ← Read.start t | none
  let t ← Read.copied "newDesc" (← Read.loops "" t)
  let (_,t) ← Read.validate false t
  let (.values x,t) ← Read.values t | none
  let (_,t) ← Read.guardsFromInner (← Read.loops "" t)
  let (_,t) ← Read.changes t
  let (_,t) ← Read.validate true t
  let [] ← onlyImmutable t | none
  return ⟨source,x⟩
end JsProof.Test262.TypedImmutableDefine
