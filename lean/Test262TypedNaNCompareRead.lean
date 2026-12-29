import Test262TypedNaNCompareSyntax

/-!
Differentiate the fixed Float32 control from a factory-built control.
Require both repeated element comparisons, both local reads and the
exact pair of loop bounds and increments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCompare
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take Reader)
open TypedCallback.Read (binding nat)
open Assignments (ascii)

namespace Read

def beginLoop : Reader Nat := fun t => do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word "FA",.comma,.word "makeCtorArg",.rp,.lc] t
  let t ← take [.word "floatTypedArrayConstructorPrecision",.lp,.word "FA",.rp,.semi]
    (← take (binding "precision") t)
  let t ← take [.word "new",.word "FA",.lp,.word "makeCtorArg",.lp] (← take (binding "samples") t)
  let (size,t) ← nat t
  let t ← take [.rp,.rp,.semi,.word "var",.word "controls",.comma,.word "idx",
    .comma,.word "aNaN",.semi] t
  let t ← take [.word "for",.lp,.word "idx",.eq,.decimal 0,.semi,.word "idx",
    .word "<",.word "NaNs",.dot,.word "length",.semi,.word "++",.word "idx",.rp,.lc] t
  return (size,← take [.word "aNaN",.eq,.word "NaNs",.lb,.word "idx",.rb,.semi] t)

def three := take [.lb,.word "aNaN",.comma,.word "aNaN",.comma,.word "aNaN",.rb]

def effect : Reader Method := fun t => do
  let t ← take [.word "controls",.eq,.word "new"] t
  if let some t := take [.word "Float32Array",.lp] t then
    let t ← take [.rp,.semi] (← three t)
    return (.fill,← take [.word "samples",.dot,.word "fill",.lp,.word "aNaN",.rp,.semi] t)
  let t ← take [.word "FA",.lp,.word "makeCtorArg",.lp] t
  let t ← take [.rp,.rp,.semi] (← three t)
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp] t then
    let t ← take [.word "samples",.comma,.str (ascii "0"),.comma,.lc] t
    return (.define,← take [.word "value",.colon,.word "aNaN",.rc,.rp,.semi] t)
  return (.assign,← take [.word "samples",.lb,.decimal 0,.rb,.eq,.word "aNaN",.semi] t)

def lane (obj : String) := take [.word obj,.lb,.word "i",.rb]

def claim (m : Method) (name : String) (t : Tokens) : Option Tokens := do
  let t ← lane name (← take [.word "assert",.lp] t)
  let t ← lane name (← take [.word "!=="] t)
  take [.comma,.word (message (decide (m = .assign)) name),.rp,.semi] t

def compare (m : Method) (t : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",.word "samples",.dot,.word "length",.semi,.word "i"] t
  let t ← take [.rp,.lc] (← KeyedScan.postfixInc t)
  let t ← take [.semi] (← lane "samples" (← take (binding "sample") t))
  let t ← take [.semi] (← lane "controls" (← take (binding "control") t))
  let t ← claim m "controls" (← claim m "samples" t)
  take [.rc,.rc,.rc,.comma,.word "floatArrayConstructors",.comma,.word "null",.comma,
    .lb,.str (ascii "immutable"),.rb,.rp,.semi] t

end Read

def parse (t : Tokens) : Option Program := do
  let (size,t) ← Read.beginLoop t
  let (m,t) ← Read.effect t
  let [] ← Read.compare m t | none
  return ⟨m,size⟩
end JsProof.Test262.TypedNaNCompare
