import JModelIteratorAdapterPlan
import JModelIteratorPolicy

/-!
Keep the parsed input fixed in the original projection and the stricter checker replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorAdapters
open Test262
def link : IteratorPolicy.Link IteratorAdapt.Program where
  original := IteratorAdapt.Verified
  check := IteratorAdapt.check
  plans := Plan
  relation := fun _ => original_iff
  checker := fun _ => check_iff
  project := fun _ => conservative

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorAdapt.Pass strict src ↔
      Accepted sys w IteratorAdapt.lexAll IteratorAdapt.parse strict src (Plan false) :=
  Series.file link.relation

def Exact := IteratorPolicy.Exact link IteratorAdapt.lexAll IteratorAdapt.parse

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorAdapt.Pass strict src :=
  IteratorPolicy.verified link ok

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens} {p : IteratorAdapt.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : IteratorAdapt.lexAll body = .ok ts) (parsed : IteratorAdapt.parse ts = some p)
    (accepted : IteratorAdapt.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  IteratorPolicy.replay link joined comment lex parsed accepted strict

end JsProof.JSCert.Registered.IteratorAdapters
