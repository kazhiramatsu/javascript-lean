import Test262DataViewResizeSyntax

/-! Arguments, the two live SameValue checks and the final assert.throws
closure. A failure to resize reaches the catch before the view operation.
The expected exception variable cannot shadow either live object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.DataViewResize
open Objects DataViews TypedArrayBrands

namespace Parser

def order : Reader Bool
  | .rp :: xs => some (false,xs)
  | .comma :: .word "false" :: .rp :: xs => some (false,xs)
  | .comma :: .word "true" :: .rp :: xs => some (true,xs)
  | _ => none

def call (name : String) : Reader Call
  | .word view :: .dot :: .word method :: .lp :: .decimal idx :: rest => do
    guard (view = name ∧ idx ≤ 4096)
    let op ← DataViewTable.lookup method
    if op.write then
      let .comma :: xs := rest | none
      let (value,xs) ← numeric xs
      let (le,xs) ← order xs
      return (⟨op,idx,some value,le⟩,xs)
    let (le,xs) ← order rest
    return (⟨op,idx,none,le⟩,xs)
  | _ => none

def observation (n : Names) (ts : Tokens) : Option (Check × Tokens) := do
  let (size,xs) ← requested n.buffer ts
  let .rc :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs ←
    handler [n.buffer,n.view] xs | none
  let (op,.comma :: xs) ← call n.view xs | none
  let (value,xs) ← expected xs
  return (⟨⟨size,op⟩,value⟩,← AccessorScripts.Parser.endAssertion xs)

def errorName (expected : String) : Reader ErrorName
  | .word target :: .gt :: .word value :: .semi :: rest => do
    guard (target = expected)
    let error ← match value with
      | "TypeError" => some ErrorName.typeError
      | "RangeError" => some ErrorName.rangeError
      | "Test262Error" => some ErrorName.testError
      | _ => none
    return (error,rest)
  | _ => none

def closure (n : Names) (expected : String) : Tokens → Option Call
  | .rc :: .word "assert" :: .dot :: .word "throws" :: .lp :: .word error :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: xs => do
    guard (expected = error)
    let (op,.semi :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .rp :: .semi :: .rc :: xs) ← call n.view xs | none
    let [] ← AccessorScripts.Parser.endAssertion xs | none
    return op
  | _ => none

def program (ts : Tokens) : Option Program := do
  let (tag,xs) ← header ts
  let ((n,s),xs) ← setup xs
  let (a,xs) ← observation n xs
  let (b,.word "var" :: .word name :: .semi :: xs) ← observation n xs | none
  guard (distinct [n.buffer,n.view,name])
  let (size,xs) ← requested n.buffer xs
  let (yes,xs) ← errorName name xs
  let xs ← handler [n.buffer,n.view,name] xs
  let (no,xs) ← errorName name xs
  let op ← closure n name xs
  return ⟨tag,s,a,b,⟨size,op⟩,yes,no⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.DataViewResize
