import Test262PromiseSurfaceReadProperty
import Test262PromiseSurfaceReadMethod

/-!
The three closed readers all consume their final token. Neither a skipped tail nor a setup without a check can yield a parsed file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
def ordinary (ts : Tokens) : Option File := do
  let (scope,setup,t) ← Read.prelude ts
  let (checks,t) ← Read.assertions scope 8 t
  let probes ← Read.probes scope t
  let f : File := {setup,checks,probes}
  guard f.hasTest
  return f

def parse (ts : Tokens) : Option File :=
  ordinary ts <|> Read.construct ts <|> Read.order ts

end JsProof.Test262.PromiseSurface
