import Test262TypedCallbackSyntax

/-!
The integer roster here is an explicitly ordered six-member array.
Keep the three buffer constructor identities distinct. Matching an
expected constructor name is a subsequent check, not a parser shortcut.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBacked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open KeyedTable.Read (take word Reader)
open TypedCallback (Parts)
open TypedCallback.Read (same finish binding)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Expected where
  | ordinary | shared | derived
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  wide : Bool
  bytes : Nat
  expected : Expected
  deriving Repr, Lean.ToExpr

def kinds (wide : Bool) : List Element :=
  if wide then TypedArrayFamily.bigints else [.int8,.uint8,.int16,.uint16,.int32,.uint32]

namespace Read

def count : Reader Nat := fun t => do
  let ⟨.decimal n,_,_⟩::ts := t | none
  guard (decide (n ≤ 4096))
  return (n,ts)

def expected : Reader Expected := fun t => do
  let (name,t) ← word t
  match name with
  | "ArrayBuffer" => return (.ordinary,t)
  | "SharedArrayBuffer" => return (.shared,t)
  | "GrossBuffer" => return (.derived,t)
  | _ => none

def roster : Parts := [.word "var",.word "int_views",.eq,.lb,.word "Int8Array",.comma,
    .word "Uint8Array",.comma,.word "Int16Array",.comma,.word "Uint16Array",.comma,
    .word "Int32Array",.comma,.word "Uint32Array",.rb,.semi]

def enter (wide : Bool) (ctor varName source : String) (t : Tokens) : Option Tokens := do
  let helper := if wide then "testWithBigIntTypedArrayConstructors"
                else "testWithTypedArrayConstructors"
  let t ← take [.word helper,.lp,.word "function",.lp,.word ctor,.comma,.word "makeCtorArg",.rp,.lc] t
  take [.word "new",.word ctor,.lp,.word source,.rp,.semi] (← take (binding varName) t)

def close (wide : Bool) : Parts :=
  if wide then [.rc,.rp,.semi] else [.rc,.comma,.word "int_views",.rp,.semi]

def tailCase (wide : Bool) (n : Nat) (ts : Tokens) : Option Program := do
  let ts ← enter wide "View1" "ta1" "sab" ts
  let ts ← enter wide "View2" "ta2" "ta1" ts
  let ts ← take [.word "ta2",.dot,.word "buffer",.dot,.word "constructor",.comma] (← take same ts)
  let (tag,ts) ← expected ts
  guard (decide (tag ≠ .derived))
  let ts ← take (close wide) (← finish ts)
  let [] ← take (close wide) ts | none
  return ⟨wide,n,tag⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "new",.word "SharedArrayBuffer",.lp] (← take (binding "sab") ts)
  let (n,ts) ← Read.count ts
  let ts ← take [.rp,.semi] ts
  if let some t := take Read.roster ts then return ← Read.tailCase false n t
  Read.tailCase true n ts
end JsProof.Test262.TypedCtorBacked
