import Test262MethodTraitProbeRead

/-! A complete method probe uses its own incoming table key.
The full source is bound to the lexed Script and every observation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.MethodTraitProbe


def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ Verified p

theorem pass {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : ∀ strict, Pass strict (script strict raw) :=
  fun strict => ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.MethodTraitProbe
