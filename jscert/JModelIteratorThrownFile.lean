import JModelIteratorThrownPlan
import JModelIteratorPolicy

/-!
Keep the parsed input fixed in the original projection and the stricter checker replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorThrown
open Test262
def link : IteratorPolicy.Link IteratorInnerThrow.Program where
  original := IteratorInnerThrow.Verified
  check := IteratorInnerThrow.check
  plans := Plan
  relation := fun _ => original_iff
  checker := fun _ => check_iff
  project := fun _ => conservative

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorInnerThrow.Pass strict src ↔
      Accepted sys w IteratorInnerThrow.lexAll IteratorInnerThrow.parse strict src (Plan false) :=
  Series.file link.relation

def Exact := IteratorPolicy.Exact link IteratorInnerThrow.lexAll IteratorInnerThrow.parse

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorInnerThrow.Pass strict src :=
  IteratorPolicy.verified link ok

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens} {p : IteratorInnerThrow.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : IteratorInnerThrow.lexAll body = .ok ts) (parsed : IteratorInnerThrow.parse ts = some p)
    (accepted : IteratorInnerThrow.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorInnerThrow.lexAll joined comment lex strict,
    parsed,(check_iff (p := p)).mpr accepted⟩

end JsProof.JSCert.Registered.IteratorThrown
