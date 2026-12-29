import Test262BufferSliceNumeric

/-!
Read the exact holder, call target, primitive sequence, foreign brand construction and
receiver passed into every borrowed slice. No extra statements may follow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSlice
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take ascii finish family throws value)


namespace Read

def property (ts : Tokens) : Option Program := do
  let ⟨.word c,_⟩ :: r ← take [.word "assert",.lp,.word "Object",.dot,.word "isExtensible",.lp] ts
    | none
  let [] ← take [.dot,.word "prototype",.dot,.word "slice",.rp,.rp,.semi] r | none
  return .property (← family c)

def ctor (s : Bool) := if s then "SharedArrayBuffer" else "ArrayBuffer"

def borrowedHead (s : Bool) : List Lexeme :=
  [.word (ctor s),.dot,.word "prototype",.dot,.word "slice",.dot,.word "call",.lp]

def probe (s : Bool) (args : List Lexeme) (ts : Tokens) :=
  throws (borrowedHead s ++ args ++ [.rp]) ts

def primitives (s : Bool) (ts : Tokens) : Option Program := do
  let r ← probe s [.word "undefined"] ts
  let r ← probe s [.word "null"] r
  let r ← probe s [.word "true"] r
  let r ← probe s [.str []] r
  let r ← probe s [.word "Symbol",.lp,.rp] r
  let [] ← probe s [.number 1] r | none
  return .throws s [.primitive .undef,.primitive .null,.primitive (.flag true),
    .primitive (.text []),.symbol,.primitive (.number (.ofNat 1))]

def objects (s : Bool) (ts : Tokens) : Option Program := do
  let r ← probe s [.lc,.rc] ts
  let [] ← probe s [.lb,.rb] r | none
  return .throws s [.object,.array]

def cross (s : Bool) (ts : Tokens) : Option Program := do
  let name := if s then "ab" else "sab"
  let body := [.word "var",.word name,.eq,.word "new",.word (ctor (!s)),
      .lp,.number 0,.rp,.semi] ++ borrowedHead s ++ [.word name,.rp]
  let [] ← throws body ts | none
  return .throws s [.buffer (!s) 0]

def invalid (s : Bool) (ts : Tokens) :=
  objects s ts <|> primitives s ts <|> cross s ts

end Read

def parse (ts : Tokens) : Option Program :=
  Read.lengths ts <|> Read.zero ts <|> Read.property ts <|>
    Read.invalid true ts <|> Read.invalid false ts

end JsProof.Test262.BufferSlice
