import Test262TypedRangeRead

/-!
The source compares two objects after an in-place call. Capture the
view and backing expectations independently. Only a direct buffer
argument, one explicit byte-width offset and no length are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open TypedCallback (Parts)
open TypedCallback.Read (binding family finish)
open TypedSetGate.Read (literal endOf)
open ByteConversions (Column)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  input : Column
  request : TypedArrays.Ranges.Request
  part : Column
  full : Column
  deriving Repr, Lean.ToExpr

namespace Read

def compare : Parts := [.word "assert",.dot,.word "compareArray",.lp]
def sample : Parts := [.word "new",.word "TA",.lp,.word "ta",.dot,.word "buffer",.comma,
    .word "TA",.dot,.word "BYTES_PER_ELEMENT",.rp,.dot,.word "copyWithin",.lp]

def expected : Reader Column := fun t => do
  let (xs,t) ← literal 11 (← take [.comma,.lb] t)
  return (xs,← finish t)

end Read

def parse (t : Tokens) : Option Program := do
  let (.numeric,t) ← family t | none
  let (xs,t) ← TypedRange.Read.constructor (← take (binding "ta") t)
  let t ← take Read.compare (← take [.semi] t)
  let (a,t) ← TypedRange.Read.copy (← take Read.sample t)
  let (ys,t) ← Read.expected t
  let (zs,t) ← Read.expected (← take [.word "ta"] (← take Read.compare t))
  let [] ← take endOf t | none
  return ⟨xs,a,ys,zs⟩
end JsProof.Test262.TypedCopyOffset
