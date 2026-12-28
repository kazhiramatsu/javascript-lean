import Test262MethodMetadata
import Test262MethodExtensions

/-! Own descriptors for selected methods added in ECMA-262 (2026). -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EditionMetadata
open Properties

def table := MethodExtensions.edition26

abbrev Tokens := MethodMetadata.Tokens
abbrev Program := MethodMetadata.Program
abbrev lexAll := MethodMetadata.lexAll
abbrev parse := MethodMetadata.parse

def check := MethodMetadata.check table
def Pass := MethodMetadata.Pass table

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  MethodMetadata.pass bind comment tokens parsed ok strict

end JsProof.Test262.EditionMetadata
