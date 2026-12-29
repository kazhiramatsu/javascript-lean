import Test262TypedTransformSyntax
import Test262TypedAnswerBoolRead

/-!
One helper body and exact member expressions. Distinguish the compareArray harness from standalone assertions. Callback parameters and return line breaks are checked at the source boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)


open TypedAnswer (Seed)
open TypedColumn (normalize Writes)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh fresh_length)
open DataViews (History)

namespace Read

open TypedAnswer.Read (endAll ret block sample cells)
open TypedCallback.Read (nat)
open TypedAnswerBool.Read (symbol list)

def distinct : Parts := [.word "assert",.dot,.word "notSameValue",.lp]
def result : Parts := [.word "result"]
def assign : Parts := result ++ [.eq,.word "sample"]
def valueFn : Parts := [.word "function",.lp,.word "v",.rp,.lc]
def callEnd : Parts := [.semi] ++ endAll
def declaration : Parts := [.word "var",.word "result",.semi]
def comparison : Parts := [.word "assert",.lp,.word "compareArray",.lp,.word "result",.comma]
def extent : Parts := result ++ [.dot,.word "length",.comma]
def constructor : Parts := [.dot,.word "constructor"]
def proto (name : String) : Parts :=
  [.word "Object",.dot,.word "getPrototypeOf",.lp,.word name,.rp]
def extra : Parts := binding "bar" ++ symbol ++ [.semi,.word "sample",.dot,.word "foo",
  .eq,.decimal 42,.semi,.word "sample",.lb,.word "bar",.rb,.eq,.decimal 1,.semi]
def noKey (field : Parts) : Parts := same ++
  [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "result",.comma] ++
  field ++ [.rp,.comma,.word "undefined"]
def buffers (t : Tokens) : Option Tokens := do
  finish (← take (distinct ++ result ++ [.dot,.word "buffer",.comma,
    .word "sample",.dot,.word "buffer"]) t)

def body : Reader Body := fun t => do
  if let some t := take block t then
    if let some t := take endAll t then return (.constant .undef,t)
    let (x,t) ← datum (← ret t)
    return (.constant (.primitive x),← take callEnd t)
  let t ← take [.word "v"] (← ret (← take valueFn t))
  if let some t := take callEnd t then return (.arg,t)
  if let some t := take [.word "*"] t then
    let (x,t) ← datum t
    return (.times x,← take callEnd t)
  let ⟨.optional,_,_⟩::t := t | none
  let (x,t) ← datum t
  return (.above x,← take callEnd t)

def filter (area : Area) : Reader Trial := fun t => do
  let (.filter,t) ← method (← take assign t) | none
  let (b,t) ← body t
  if area = .plain then return (⟨false,b,.separate⟩,← buffers t)
  let (xs,t) ← cells 10 (← take (comparison ++ [.lb]) t)
  return (⟨false,b,.values xs⟩,← finish (← take [.rp] t))

def pair (area : Area) (t : Tokens) : Option CallsFor := do
  let (a,t) ← filter area (← take declaration t)
  let (b,t) ← filter area t
  let [] ← take endAll t | none
  return .explicit [a,b]

def nested (area : Area) (t : Tokens) : Option CallsFor := do
  let (rows,t) ← list .unchanged 16 0 (← take [.lb] t)
  let t ← take (TypedAnswerBool.Read.each ++ binding "result" ++ [.word "sample"]) t
  let (.filter,t) ← method t | none
  let t ← take ([.word "val"] ++ callEnd) (← ret (← take block t))
  let (goal,t) ← match area with
    | .compare => do
      let t ← take (comparison ++ [.word "sample",.rp]) t
      pure (Check.same,t)
    | .plain => do
      let (n,t) ← nat (← take (same ++ extent) t)
      pure (Check.count n,t)
  let [] ← take ([.comma,.word "val",.rp,.semi] ++ endAll ++ endAll) t | none
  return .iterate rows goal

def length : Reader Nat := fun t => do
  let (n,t) ← nat (← take (same ++ extent) t)
  return (n,← finish t)

def missing (t : Tokens) : Option Check := do
  let (n,t) ← length t
  let t ← finish (← take (noKey [.str (ascii "foo")]) t)
  let t ← finish (← take (noKey [.word "bar"]) t)
  let [] ← take endAll t | none
  return .noExtras n

def index (i : Nat) : Reader Datum := fun t => do
  let (x,t) ← datum (← take (same ++ result ++ [.lb,.decimal i,.rb,.comma]) t)
  return (x,← finish t)

def indices : Nat → Nat → Tokens → Option Column
  | 0,_,_ => none
  | n+1,i,t => do
    let (x,t) ← index i t
    if let some [] := take endAll t then return [x]
    return x :: (← indices n (i+1) t)

def sameCtor (t : Tokens) : Option Check := do
  let t ← finish (← take (distinct ++ result ++ [.comma,.word "sample"]) t)
  let t ← take (same ++ result ++ constructor ++ [.comma]) t
  if let some t := take [.word "TA"] t then
    let (_,t) ← text (← take [.word "assert",.lp,.word "result",.word "instanceof",
      .word "TA",.comma] (← finish t))
    let t ← take [.plus,.word "TA",.dot,.word "name",.rp,.semi] t
    let t ← finish (← take (same ++ proto "result" ++ [.comma] ++ proto "sample") t)
    let (n,t) ← length t
    let [] ← take endAll (← buffers t) | none
    return .blank n
  let t ← finish (← take ([.word "sample"] ++ constructor) t)
  let (n,t) ← length t
  let [] ← take endAll (← buffers t) | none
  return .independent n

def single (t : Tokens) : Option CallsFor := do
  let tagged := take extra t
  let (.map,t) ← method (← take ([.word "var"] ++ assign) (tagged.getD t)) | none
  let (b,t) ← body t
  let goal ← if tagged.isSome then missing t else
    (indices 10 0 t).map Check.indices <|> sameCtor t
  return .explicit [⟨true,b,goal⟩]

end Read

def parse (area : Area) (ts : Tokens) : Option Program := do
  let (f,t) ← family ts
  let (seed,t) ← TypedAnswer.Read.sample "sample" t
  let calls ← Read.nested area t <|> Read.pair area t <|>
    (if area = .plain then Read.single t else none)
  return ⟨f,seed,calls⟩
end JsProof.Test262.TypedTransform
