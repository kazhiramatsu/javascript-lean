import Test262TypedRABProbeRead

/-!
A single includes(undefined, index) call. The method form of valueOf
accepts no parameters, performs exactly one resize to zero and returns
a numeric literal on the same line. Public lengths are assertions on
both sides of the search. With the helper, the only enabled factory is
passthrough and the byte lengths are relative to the element width.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABProbe
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open Resizable (Block)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory emitted concrete)
open IteratorSearch (Case Edit Assertion entry start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat name)
open TypedArrays.Search (Input Backing Invoked Matched)

namespace Single

structure Program where
  helper : Bool
  size : Nat
  maximum : Nat
  offset : Nat
  count : Nat
  position : Number
  answer : Bool
  final : Nat
  deriving Repr, Lean.ToExpr

namespace Read
abbrev Parts := List KeyedTable.Read.Atom

def length : Reader Nat := fun t => do
  let (k,t) ← nat (← take [.word "assert",.dot,.word "sameValue",.lp,.word "ta",.dot,
    .word "length",.comma] t)
  return (k,← take [.rp,.semi] t)

def verdict : Reader Bool := fun t => do
  let (.flag b,t) ← datum (← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "result",.comma] t) | none
  return (b,← take [.rp,.semi] t)

def index (decl : String) : Reader Number := fun t => do
  let ⟨.word "return",_,_⟩::arg::t ← take [.word decl,.word "index",.eq,.lc,
    .word "valueOf",.lp,.rp,.lc,.word "rab",.dot,.word "resize",.lp,.decimal 0,.rp,.semi] t | none
  guard (!arg.line)
  let (position,t) ← number (arg::t)
  return (position,← take [.semi,.rc,.rc,.semi] t)

def operation (decl : String) : Parts := [.word decl,.word "result",.eq,.word "ta",.dot,
  .word "includes",.lp,.word "undefined",.comma,.word "index",.rp,.semi]

def direct (t : Tokens) : Option Program := do
  let (size,t) ← nat (← take [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (maximum,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi] t
  let (offset,parts,t) ← (do
    if let some rest := take [.word "let",.word "byteOffset",.eq] t then
      let (k,t) ← nat rest
      return (k,[.comma,.word "byteOffset"],← take [.semi] t)
    return (0,([] : Parts),t))
  let (position,t) ← index "let" (← take ([.word "let",.word "ta",.eq,.word "new",
    .word "Int8Array",.lp,.word "rab"] ++ parts ++ [.rp,.semi]) t)
  let (count,t) ← length t
  let (final,t) ← length (← take (operation "let") t)
  let (answer,[]) ← verdict t | none
  return ⟨false,size,maximum,offset,count,position,answer,final⟩

def helper (t : Tokens) : Option Program := do
  let ⟨.word "=>",_,false⟩::t ← take [.word "testWithTypedArrayConstructors",.lp,.word "TA"] t
    | none
  let width : Parts := [.word "TA",.dot,.word "BYTES_PER_ELEMENT"]
  let (count,t) ← length (← take ([.lc,.word "var",.word "rab",.eq,.word "new",
    .word "ArrayBuffer",.lp] ++ width ++ [.comma,.lc,.word "maxByteLength",.colon] ++ width ++
    [.rc,.rp,.semi,.word "var",.word "ta",.eq,.word "new",.word "TA",.lp,.word "rab",.rp,.semi]) t)
  let (position,t) ← index "var" t
  let (answer,t) ← verdict (← take (operation "var") t)
  let (final,t) ← length t
  let [] ← take [.rc,.comma,.word "null",.comma,.lb,.str (Assignments.ascii "passthrough"),
    .rb,.rp,.semi] t | none
  return ⟨true,1,1,0,count,position,answer,final⟩

end Read

def parse (t : Tokens) : Option Program := Read.direct t <|> Read.helper t

end Single
end JsProof.Test262.TypedRABProbe
