import Test262ClassNativeSyntax

/-!
Each helper invocation binds the actual constructor parameter. Only
literal writes at distinct indices are supported. Prototypes and
observed fields must refer to the same instance as the constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

namespace Read
open KeyedTable.Read (Reader take word text)

def write : Reader (Nat × Nat) := fun t => do
  let (i,t) ← natural (← take [.word "this",.lb] t)
  let (n,t) ← natural (← take [.rb,.eq] t)
  return ((i,n),← take [.semi] t)

def readAt (x : String) (i : Nat) : Reader Nat := fun t => do
  numExpected (← take [.word x,.lb,.decimal i,.rb] (← assertion t))

def stores (t : Tokens) : Option Program := do
  let (x,t) ← derived "Uint8Array" t
  let (n,t) ← natural (← take [.word "constructor",.lp,.rp,.lc,.word "super",.lp] t)
  let ((i,a),t) ← write (← take [.rp,.semi] t)
  let ((j,b),t) ← write t
  guard (i != j && n ≤ 1024)
  let (v,t) ← variableOf x (← take [.rc,.rc] t)
  let (len,t) ← length v "length" (← take [.rp,.semi] t)
  let (bytes,t) ← length v "byteLength" t
  let (left,t) ← readAt v i t
  let (right,t) ← readAt v j t
  let t ← close (← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word v,.rp,.comma,
    .word x,.dot,.word "prototype"] (← assertion t))
  let (tag,t) ← text (← take [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp,.word v,.rp,.comma] (← assertion t))
  let [] ← close t | none
  return .stores ⟨x,n,i,a,j,b,len,bytes,left,right,tag⟩

def typedLength (x : String) : Reader TypedCase := fun t => do
  let (v,t) ← variableOf x (← take [.rc] t)
  let (n,t) ← natural t
  guard (n ≤ 1024)
  let (a,t) ← length v "length" (← take [.rp,.semi] t)
  return (.length x n a,t)

def typedEmpty (base x : String) : Reader TypedCase := fun t => do
  let t ← take [.word "constructor",.lp,.rp,.lc,.rc,.rc] t
  let (y,t) ← derived base (← throws "ReferenceError" x t)
  guard (y != x)
  let t ← take [.word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,.semi,.rc,.rc] t
  return (.missing x y,← take [.word "new",.word y,.lp,.rp,.semi] t)

def typed (t : Tokens) : Option Program := do
  let (base,t) ← cls (← take [.word "testWithTypedArrayConstructors",.lp,
    .word "function",.lp] t)
  let (x,t) ← derived base (← take [.rp,.lc] t)
  let (p,t) ← typedLength x t <|> typedEmpty base x t
  let [] ← take [.rc,.rp,.semi] t | none
  return .typed base p

end Read

def parse (t : Tokens) : Option Program :=
  Read.typed t <|> Read.slice t <|> Read.view t <|> Read.promise t <|> Read.stores t
end JsProof.Test262.ClassNative
