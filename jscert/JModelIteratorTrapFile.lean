import JModelIteratorTrapPlan
import JModelIteratorPolicy

/-!
Keep the parsed input fixed in the original projection and the stricter checker replay.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262
def link : IteratorPolicy.Link IteratorTrap.Program where
  original := IteratorTrap.Verified
  check := IteratorTrap.check
  plans := Plan
  relation := fun _ => original_iff
  checker := fun _ => check_iff
  project := fun _ => conservative

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorTrap.Pass strict src ↔
      Accepted sys w IteratorTrap.lexAll IteratorTrap.parse strict src (Plan false) :=
  Series.file link.relation

def Exact := IteratorPolicy.Exact link IteratorTrap.lexAll IteratorTrap.parse

theorem exact_pass {strict : Bool} {src : String} (ok : Exact strict src) :
    IteratorTrap.Pass strict src :=
  IteratorPolicy.verified link ok

theorem replay {src header body : String} {ts : Test262.Runtime.Tokens} {p : IteratorTrap.Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : IteratorTrap.lexAll body = .ok ts) (parsed : IteratorTrap.parse ts = some p)
    (accepted : IteratorTrap.check p = true) (strict : Bool) :
    Exact strict (script strict src) :=
  ⟨ts,p,lexedWith IteratorTrap.lexAll joined comment lex strict,parsed,(check_iff (p := p)).mpr accepted⟩

end JsProof.JSCert.Registered.IteratorTrapVM
