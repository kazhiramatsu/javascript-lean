import Test262AnnexCallTargetRead

/-! Only non-strict scripts in an Annex B.3.9 host are in scope.
The full source is bound to the lexed Script and every observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.AnnexCallTarget
open Objects.WebCallTarget

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Verified p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lexAll bind comment tokens false,parsed,check_iff.mp ok⟩

theorem no_strict {src : String} : ¬ Pass true src := fun ok => Bool.noConfusion ok.1

end JsProof.Test262.AnnexCallTarget
