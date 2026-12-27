import Test262CompoundMissingSyntax

/-!
Read only the complete try/catch form with explicit diagnostic
throws, or an assert.throws callback with one assignment or direct eval.
The inner eval text must itself parse as a single simple assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundMissing
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open CompoundEnv (context initial unsupported referenceError referenceMatch)
open Objects.Compound.Env (Record)
namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal assertionEnd endStatement)
open Compound.Read (operator binding)

def diagnostic (x : String) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] ts
  sameLine t
  let (_,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t)
  take [.plus,.lp,.word x,.rp,.rp,.semi] t

def assign (ts : Tokens) : Option (Fault × Tokens) := do
  if let some t := take [.word "var",.word "x",.eq] ts then
    let (old,t) ← literal t
    let (op,t) ← operator (← take [.semi,.word "var",.word "z",.eq,.lp,.word "x"] t)
    return (.rhs "x" old op "y",← take [.word "y",.rp,.semi] t)
  let (op,t) ← operator (← take [.word "var",.word "z",.eq,.lp,.word "x"] ts)
  let (rhs,t) ← literal t
  return (.lhs "x" op rhs,← take [.rp,.semi] t)

def caught (ts : Tokens) : Option Test := do
  let (fault,t) ← assign ts
  let t ← diagnostic "z" t
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.lp,.word "e",
    .word "instanceof",.word "ReferenceError",.rp,.word "!==",.word "true",.rp,.lc] t
  let [] ← take [.rc,.rc] (← diagnostic "e" t) | none
  return ⟨fault,.instanceOf⟩

def callback (ts : Tokens) :=
  take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc] ts

def readBack (ts : Tokens) : Option Test := do
  let (value,t) ← literal ts
  let (op,t) ← operator (← take [.word "value"] (← callback (← take [.semi] t)))
  let t ← take [.word "unresolved",.semi,.rc,.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word "value",.comma] t
  let (expected,t) ← literal t
  let [] ← assertionEnd t | none
  return ⟨.rhs "value" value op "unresolved",.constructor (some expected)⟩

def inner (source : Text) : Option Test := do
  guard (source.all (fun u => u ≤ 127))
  let .ok ts := Compound.lexAll (String.ofList (source.map Char.ofNat)) | none
  let (x,t) ← binding ts
  let (op,t) ← operator t
  let (rhs,t) ← literal t
  let [] ← take [.semi] t | none
  return ⟨.lhs x op rhs,.constructor none⟩
end Read

abbrev lexAll := Compound.lexAll
def parse (ts : Tokens) : Option Program := do
  if let some t := ProtoRealm.Read.take [.word "try",.lc] ts then return .direct (← Read.caught t)
  if let some t := ProtoRealm.Read.take [.word "var",.word "value",.eq] ts then
    return .direct (← Read.readBack t)
  let t ← Read.callback ts
  if let some t := ProtoRealm.Read.take [.word "eval",.lp] t then
    let (.string source,t) ← ProxyOrigin.Read.stringKey t | none
    let [] ← ProtoRealm.Read.take [.rp,.semi,.rc,.rp,.semi] t | none
    return .eval source
  let (op,t) ← Compound.Read.operator (← ProtoRealm.Read.take [.word "unresolved"] t)
  let (rhs,t) ← ObjectBox.Read.literal t
  let [] ← ProtoRealm.Read.take [.semi,.rc,.rp,.semi] t | none
  return .direct ⟨.lhs "unresolved" op rhs,.constructor none⟩

def Program.materialize : Program → Option Test
  | .direct test => some test
  | .eval source => Read.inner source
end JsProof.Test262.CompoundMissing
