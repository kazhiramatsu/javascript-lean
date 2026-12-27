import Test262ClassForbiddenParse
import Test262ClassForbiddenMethod

/-!
Forbidden extensions on synchronous class and object methods. Pass implies
the unextended result and a separate robust result over all admissible
pure observations in the current strictness mode.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

def Program.Success (p : Program) (strict : Bool) : Prop :=
  Finished p .absent ∧ ∀ host, Own.Allowed host strict p.method.strict → Finished p host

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
end JsProof.Test262.Classes.Restricted
