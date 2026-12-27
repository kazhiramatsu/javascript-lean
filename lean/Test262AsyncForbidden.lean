import Test262AsyncForbiddenRead
import Test262AsyncForbiddenChecks

/-!
Both the standard and the explicitly admitted extension semantics must
finish with one successful $DONE. Failure of the check on a parsed
program exposes a concrete extension and an operational failed trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Classes.Restricted (alternative alternative_allowed)
open Values

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success strict

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,Program.success ok strict⟩

def Diagnostic (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll false effective ts ∧ parse ts = some p ∧
    p.Allowed false alternative ∧
    p.run alternative 2 = some (p.after alternative,p.observation alternative,p.done alternative) ∧
    ¬ Async.Accepted .normal (p.done alternative).observed ∧
    ((p.done alternative).reports = [.testError 0,Async.undef] ∨
      (p.done alternative).reports = [.testError 1]) ∧
    (p.done alternative).tasks.queue = [] ∧ (p.done alternative).tasks.unhandled = []

theorem refuted {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (bad : p.check = false) : Diagnostic (script false src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens false,read,(safe (parsed read).2).refuted bad⟩

end JsProof.Test262.AsyncForbidden
