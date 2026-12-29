import Test262TypedWindow

/-!
The inline method, descriptor, receiver, arguments, independent
factory invocations and right hand sides must match. The selected
arraybuffer filter is part of the source. Captured coefficients stay
explicit until the arithmetic check.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Trial where
  | tag (n : Nat)
  | buffer (n : Nat)
  | size (bytes : Bool) (first n expected : Nat)
  | offset (first factor n m copied : Nat)
  | inherits (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Program where
  | plain (g : Getter)
  | visits (k : Family) (test : Trial)
  deriving Repr, Lean.ToExpr

namespace Read

def descriptor : Parts :=
  binding "TypedArrayPrototype" ++ [.word "TypedArray",.dot,.word "prototype",.semi] ++
  binding "getter" ++ [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,
    .word "TypedArrayPrototype",.comma]

def getter : Reader Getter := fun t => do
  let (name,t) ← text (← take descriptor t)
  let g ← if name = ascii "buffer" then some Getter.buffer
    else if name = ascii "length" then some .length
    else if name = ascii "byteLength" then some .byteLength
    else if name = ascii "byteOffset" then some .byteOffset
    else none
  return (g,← take [.rp,.dot,.word "get",.semi] t)

def fail (arg : Parts) (t : Tokens) : Option Tokens := do
  let t ← take (raises "TypeError" ++ [.word "getter",.dot,.word "call",.lp] ++
    arg ++ [.rp,.semi,.rc]) t
  finish t

def block : Parts := [.word "new",.word "ArrayBuffer",.lp,.decimal 8,.rp]

def plain (t : Tokens) : Option Tokens := do
  let t ← fail [.lc,.rc] t
  let t ← fail [.lb,.rb] t
  let t ← take (binding "ab" ++ block ++ [.semi]) t
  let t ← fail [.word "ab"] t
  let t ← take (binding "dv" ++ [.word "new",.word "DataView",.lp] ++
    block ++ [.comma,.decimal 0,.rp,.semi]) t
  fail [.word "dv"] t

def build : Parts := [.word "new",.word "TA",.lp]
def make : Parts := [.word "makeCtorArg",.lp]
def width : Parts := [.word "TA",.dot,.word "BYTES_PER_ELEMENT"]

def create (x : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (binding x ++ build ++ make) t)
  return (n,← take [.rp,.rp,.semi] t)

def allocate (x : String) : Reader Nat := fun t => do
  let (n,t) ← nat (← take (binding x ++ make) t)
  return (n,← take [.rp,.semi] t)

def inherited : Reader Trial := fun t => do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.lp,.word "TA",.comma,
    .word "makeCtorArg",.rp] t
  let ⟨.word "=>",_,false⟩ :: t := t | none
  let (n,t) ← create "typedArray" (← take [.lc] t)
  let t ← take (binding "o" ++ [.lc,.rc,.semi,.word "Object",.dot,.word "setPrototypeOf",
    .lp,.word "o",.comma,.word "typedArray",.rp,.semi]) t
  return (.inherits n,← fail [.word "o"] t)

def compare (x field : String) : Parts := same ++ [.word x,.dot,.word field,.comma]

def endBuffer := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "arraybuffer"),
  .rb,.rp,.semi]

def offset (first : Nat) : Reader Trial := fun t => do
  let (factor,t) ← nat (← take (binding "offset") t)
  let t ← take ([.word "*"] ++ width ++ [.semi]) t
  let (n,t) ← allocate "buffer1" t
  let arg : String → Parts := fun x => [.word x,.comma,.word "offset",.rp,.semi]
  let t ← take (binding "ta2" ++ build ++ arg "buffer1" ++
    compare "ta2" "byteOffset" ++ [.word "offset"]) t
  let (m,t) ← allocate "buffer2" (← finish t)
  let t ← take (binding "sample" ++ build ++ arg "buffer2" ++ binding "ta3" ++ build ++
    [.word "sample",.rp,.semi] ++ compare "ta3" "byteOffset") t
  let (copied,t) ← nat t
  return (.offset first factor n m copied,← endBuffer (← finish t))

def numeric : Reader Trial := fun t => do
  let declaration := take (binding "bytesPerElement" ++ width ++ [.semi]) t
  let t ← take (binding "ta1" ++ build ++ [.rp,.semi] ++ same ++ [.word "ta1",.dot])
    (declaration.getD t)
  let (field,t) ← word t
  let (first,t) ← nat (← take [.comma] t)
  let t ← finish t
  if field = "byteOffset" then
    guard (!declaration.isSome)
    return ← offset first t
  let isBytes := declaration.isSome
  guard (field = if isBytes then "byteLength" else "length")
  let (n,t) ← create "ta2" t
  let (expected,t) ← nat (← take (compare "ta2" field) t)
  let t ← if isBytes then take [.word "*",.word "bytesPerElement"] t else some t
  return (.size isBytes first n expected,← TypedSpecies.Read.endAll (← finish t))

def body : Reader Trial := fun t => do
  if let some (n,t) := create "ta" t then
    let t ← take (same ++ [.word "ta",.lb,.word "Symbol",.dot,.word "toStringTag",.rb,
      .comma,.word "TA",.dot,.word "name"]) t
    return (.tag n,← TypedSpecies.Read.endAll (← finish t))
  if let some (n,t) := allocate "buffer" t then
    let t ← take (binding "ta" ++ build ++ [.word "buffer",.rp,.semi] ++
      compare "ta" "buffer" ++ [.word "buffer"]) t
    return (.buffer n,← endBuffer (← finish t))
  numeric t

end Read

def parse (t : Tokens) : Option Program := do
  if let some (g,t) := Read.getter t then
    if let some [] := Read.plain t then return .plain g
    guard (g = .buffer)
    let (test,t) ← Read.inherited t
    let [] ← TypedSpecies.Read.endAll t | none
    return .visits .numeric test
  let (f,t) ← family t
  let (test,[]) ← Read.body t | none
  return .visits f test
end JsProof.Test262.TypedGetter
