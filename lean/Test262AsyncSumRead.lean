import Test262AsyncSumProbe
import Test262AsyncFromSyncSyntax

/-!
Admit only two primitive awaits, additive precedence, an immediate call, exact native prototype and a single then with bound local v. A mismatch cannot become an implicit successful completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncSum
open JsProof.Values (Number Datum Text)
open AsyncEdge (Driver Op Execution)
open GeneratorMeta (V key flag str ascii)

open JsProof.Test262.Runtime (Tokens)
open AsyncFromSync (take start tight numberToken)

abbrev lex := AsyncFromSync.lexAll

def literal (ts : Tokens) : Option (Number × Tokens) := do
  let (v,t) ← numberToken ts
  guard (v ≤ 9007199254740991)
  pure (Number.ofNat v,t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "p",.eq,.lp] ts
  let t ← take [.lp,.rp] (← AsyncFromSync.start "async" t)
  let (a,t) ← literal (← take [.arrow,.word "await"] (← tight t))
  let (b,t) ← literal (← take [.plus,.word "await"] t)
  let t ← take [.rp,.lp,.rp,.semi,
    .word "assert",.lp,.word "Object",.dot,.word "getPrototypeOf",.lp,.word "p",.rp,
    .same,.word "Promise",.dot,.word "prototype",.rp,.semi,
    .word "p",.dot,.word "then",.lp,.word "function",.lp,.word "v",.rp,.lc,
    .word "assert",.dot,.word "sameValue",.lp,.word "v",.comma] t
  let (expect,t) ← literal t
  let [] ← take [.rp,.semi,.word "$DONE",.lp,.rp,.semi,.rc,.comma,.word "$DONE",.rp,.semi] t
    | none
  pure ⟨a,b,expect⟩

end JsProof.Test262.AsyncSum
