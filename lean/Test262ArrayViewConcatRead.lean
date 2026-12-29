import Test262ArrayViewConcatSyntax

/-!
The descriptor value, expected length, loop bound, constructor list
and the parallel Math.pow divisors are read independently. The optional
Float16 constructor is added only by the matching feature branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedArrays (Element)
open Assignments (ascii)
open Arrays (maxLength)

namespace Read

def init (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "concatTypedArray",.lp,.word "type",.comma,
    .word "elems",.comma,.word "modulo",.rp,.lc] t
  let t ← take [.word "new",.word "Array",.lp,.word "elems",.rp,.semi] (← take (binding "items") t)
  let t ← take [.word "new",.word "type",.lp,.word "elems",.rp,.semi] (← take (binding "ta_by_len") t)
  let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",.word "elems",.semi,.word "++",.word "i",.rp,.lc] t
  pure t

def stores (t : Tokens) : Option Tokens := do
  let t ← take [.word "ta_by_len",.lb,.word "i",.rb,.eq,.word "items",.lb,.word "i",.rb,.eq] t
  let t ← eq3 (← take [.word "modulo"] t)
  let t ← take [.word "false",.word "?",.word "i",.colon,.word "elems",
    .word "%",.word "modulo",.semi,.rc] t
  take [.word "new",.word "type",.lp,.word "items",.rp,.semi] (← take (binding "ta") t)

def compare : Parts :=
  [.word "assert",.dot,.word "compareArray",.lp,.lb,.rb,.dot,.word "concat",.lp]

def spread (source expected : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word source,.lb,.word "Symbol",.dot,.word "isConcatSpreadable",
    .rb,.eq,.word "true",.semi] t
  take [.word source,.rp,.comma,.word expected,.rp,.semi] (← take compare t)

def pair (x : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word x,.comma,.word x,.rp,.comma,.lb] (← take compare t)
  spread x "items" (← take [.word x,.comma,.word x,.rb,.rp,.semi] t)

def special : Reader (Nat × Nat) := fun t => do
  let t ← take [.word "ta",.eq,.word "new",.word "type",.lp,.decimal 1,.rp,.semi] t
  let t ← take [.word "ta",.lb,.decimal 0,.rb,.semi] (← take (binding "defValue") t)
  let (k,t) ← size (← take [.word "new",.word "Array",.lp] (← take (binding "expected") t))
  let t ← take [.rp,.semi,.word "expected",.lb,.decimal 0,.rb,.eq,.word "defValue",.semi] t
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "ta",.comma] t
  let t ← take [.str (ascii "length")] t
  let (n,t) ← size (← take [.comma,.lc,.word "value",.colon] t)
  let t ← spread "ta" "expected" (← take [.rc,.rp,.semi] t)
  return ((k,n),← take [.rc] t)

def feature (t : Tokens) : Option Tokens := do
  let t ← take [.semi,.word "if",.lp,.word "typeof",.word "Float16Array",.word "!=="] t
  let t ← take [.str (ascii "undefined")] t
  let t ← take [.rp,.lc,.word "max",.dot,.word "push",.lp,.word "false",.rp,.semi] t
  take [.word "TAs",.dot,.word "push",.lp,.word "Float16Array",.rp,.semi,.rc,.word "TAs"] t

def script (t : Tokens) : Option Program := do
  let t ← pair "ta_by_len" (← pair "ta" (← stores (← init t)))
  let ((k,n),t) ← special t
  let (mods,t) ← list modulus 8 (← take [.lb] (← take (binding "max") t))
  let t ← take [.semi] t
  let head := take (binding "TAs") t
  let (ctors,t) ← list ctor 8 (← take [.lb] (head.getD t))
  let t ← if head.isSome then feature t else some t
  let t ← take [.dot,.word "forEach",.lp,.word "function",.lp,.word "ctor",.comma,
    .word "i",.rp,.lc] t
  let (nItems,t) ← size (← take [.word "concatTypedArray",.lp,.word "ctor",.comma] t)
  let [] ← take [.comma,.word "max",.lb,.word "i",.rb,.rp,.semi,.rc,.rp,.semi] t | none
  return ⟨nItems,k,n,mods,ctors,head.isSome⟩

end Read

def parse := Read.script
end JsProof.Test262.ArrayViewConcat
