import Test262FunctionForbiddenCall

/-!
The result includes the unextended Script and every admissible ordinary
caller projection for this outer strictness and active function.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
def Program.Success (p : Program) (strict : Bool) : Prop :=
  Finished p .absent ∧ ∀ host, Own.Allowed host strict (strict || p.binding.directive) →
    Finished p host

theorem Program.success {p : Program} (ok : p.check = true) (strict : Bool) :
    p.Success strict :=
  ⟨p.finished ok strict (Own.standard _ _),fun _ allowed => p.finished ok strict allowed⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success strict

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok strict⟩
end JsProof.Test262.FunctionRestricted
