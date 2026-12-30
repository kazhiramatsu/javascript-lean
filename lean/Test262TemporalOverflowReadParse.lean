import Test262TemporalOverflowReadSyntax

/-!
Check error classes, the result variable, and the order and arguments of both splice calls before the semantic checks.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)

namespace Read

def finish (name : String) (named : Bool) (ts : Tokens) := do
  compare named (← take [.comma,.word name,.rp,.rp,.semi] ts)

def malformed (ts : Tokens) : Option Program := do
  let (opt,t) ← setup (← init ts)
  let (f,t) ← throwing "RangeError" t
  let (s,t) ← string t
  let [] ← finish opt.id false t | none
  return .malformed opt f s

def successful : Reader (Family × Text × Expect) := fun ts => do
  let (f,t) ← fromCall (← take [.word "const",.word "result",.eq] ts)
  let (s,t) ← string t
  let t ← compare true (← take [.comma,.word "options",.rp,.semi] t)
  let (kind,t) ← TemporalInlineOptions.openTest t
  let (.date e,t) ← TemporalInlineOptions.closeTest kind (← take [.word "result"] t) | none
  return ((f,s,e),t)

def calls (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "expected",.eq,.lb] ts
  let (expected,t) ← TemporalOptions.Read.strings 64 t
  let (b,t) ← wrapped (← init (← take [.semi] t))
  let ((f,s,e),t) ← successful t
  let (g,⟨.js (.number n),_⟩::t) ← throwing "TypeError" (← clear t) | none
  guard (g = f)
  let (h,t) ← throwing "RangeError" (← clear (← finish "options" false t))
  guard (h = f)
  let (record,t) ← TemporalTypes.Read.literal t
  let [] ← finish "options" true t | none
  return .calls ⟨expected,b,f,s,e,n,record⟩

end Read

def parse (ts : Tokens) : Option Program := Read.malformed ts <|> Read.calls ts

end JsProof.Test262.TemporalOverflowRead
