import Test262HarnessTypedFill

/-!
Read the table by property name. Permit arbitrary field order and trailing commas inside singleton arrays. Reject duplicate fields, non-zero indices and a line break before postfix ++.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessTyped
open Objects Objects.DataViews
open Values (Number Text Datum)
open TypedArrayFamily (Features Family firstFresh)
open ByteConversions (Field Row)
open TypedArrayConversion (element Device Method Written seed)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

namespace Decode
def field (name : String) : List Field → Option Field
  | [] => none
  | f::fs => if name = f.name then some f else field name fs

def singleton (t : Tokens) : Option (Nat × Tokens) := do
  let (x,t) ← numberToken (← take [.colon,.lb] t)
  guard (x ≤ 65535)
  pure (x,← take [.rb] (AsyncFromSync.optionalComma t))

def columns : Nat → Tokens → Option (List (Field × Nat) × Tokens)
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | n+1,⟨.word key,_⟩::ts => do
    let f ← field key ByteConversions.fields
    let (x,t) ← singleton ts
    if let some tail := take [.comma] t then
      let (fs,t) ← columns n tail
      guard ((expected f fs).isNone)
      return ((f,x)::fs,t)
    pure ([(f,x)],← take [.rc] t)
  | _,_ => none

def callbackHead := take [.word "testTypedArrayConversions",.lp,.word "bcv",.comma,.word "function",
  .lp,.word "TA",.comma,.word "value",.comma,.word "expected",.comma,.word "initial",.rp,.lc,
  .word "var",.word "sample",.eq,.word "new",.word "TA",.lp,.lb,.word "initial",.rb,.rp,.semi,
  .word "sample",.dot,.word "fill",.lp,.word "value",.rp,.semi,
  .word "assert",.dot,.word "sameValue",.lp,.word "initial",.comma]
end Decode

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "callCount",.eq,.number 0,.semi,.word "var",.word "bcv",
    .eq,.lc,.word "values"] t
  let (x,t) ← Decode.singleton t
  let (fs,t) ← Decode.columns 10 (← take [.comma,.word "expected",.colon,.lc] t)
  let (init,t) ← numberToken (← Decode.callbackHead (← take [.rc,.semi] t))
  guard (init ≤ 1)
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "sample",.lb,
    .number 0,.rb,.comma,.word "expected",.rp,.semi,.word "callCount"] t
  let [] ← take [.increment,.semi,.rc,.rp,.semi] (← tight t) | none
  pure ⟨x,fs,init⟩

end JsProof.Test262.HarnessTyped
