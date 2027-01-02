import JModelIteratorBorrowAccessor
import JModelIteratorPolicy

/-!
Keep the parsed input fixed in the original projection and the stricter checker replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBorrow
open Test262
def link : IteratorPolicy.Link IteratorPass.Program where
  original := IteratorPass.Verified
  check := IteratorPass.check
  plans := Plan
  relation := fun _ => original_iff
  checker := fun _ => check_iff
  project := fun _ => conservative

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorPass.Pass strict src ↔
      Accepted sys w IteratorPass.lexAll IteratorPass.parse strict src (Plan false) :=
  Series.file link.relation

def Exact := IteratorPolicy.Exact link IteratorPass.lexAll IteratorPass.parse

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorPass.Pass strict src :=
  IteratorPolicy.verified link ok

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens} {p : IteratorPass.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : IteratorPass.lexAll body = .ok ts) (parsed : IteratorPass.parse ts = some p)
    (accepted : IteratorPass.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  IteratorPolicy.replay link joined comment lex parsed accepted strict

end JsProof.JSCert.Registered.IteratorBorrow
