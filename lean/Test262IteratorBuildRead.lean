import Test262IteratorBuildSyntax

/-!
The initially non-writable property must be configurable. The
expected value and supplied element are independent literals. The
generator grammar forbids a line terminator after yield.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

namespace Read
open IteratorCopy.Read (define endObject)

def items : Reader (Bool × Nat) := fun ts => do
  let t ← take [.word "var",.word "items",.eq] ts
  if let some t := take [.word "function",.word "*",.lp,.rp,.lc,.word "yield"] t then
    let ⟨_,_,false⟩::_ := t | none
    let (x,t) ← small t
    return ((true,x),← take [.semi,.rc,.semi] t)
  let (x,t) ← small (← take [.lc,.str [48],.colon] t)
  let t ← take [.comma,.word "length",.colon,.decimal 1] t
  return ((false,x),← take [.semi] (← endObject t))

def replace (t : Tokens) : Option Program := do
  let ((gen,x),t) ← items t
  let t ← take [.word "var",.word "A",.eq,.word "function",.lp,.word "_length",.rp,.lc] t
  let (seed,t) ← small (← take (define ++ [.word "this",.comma,.str [48],.comma,
    .lc,.word "value",.colon]) t)
  let t ← take [.comma,.word "writable",.colon,.word "false",.comma,.word "enumerable",
    .colon,.word "false",.comma,.word "configurable",.colon,.word "true"] t
  let t ← take ([.rp,.semi,.rc,.semi,.word "var",.word "res",.eq] ++
    fromCall "A" ++ [.word "items"]) (← endObject t)
  let t ← if gen then take [.lp,.rp] t else some t
  let (v,t) ← small (← take [.rp,.semi,.word "verifyProperty",.lp,.word "res",.comma,
    .str [48],.comma,.lc,.word "value",.colon] t)
  let t ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",
    .colon,.word "true",.comma,.word "configurable",.colon,.word "true"] t
  let [] ← take [.rp,.semi] (← endObject t) | none
  return .replace gen seed x v

end Read

def parse (t : Tokens) : Option Program :=
  Read.forward t <|> Read.custom t <|> Read.emptyObject t <|> Read.fallback t <|> Read.replace t
end JsProof.Test262.IteratorBuild
