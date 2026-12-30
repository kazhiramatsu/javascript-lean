import Test262DirectiveWriteRead

/-!
Profiles in this family accept only noStrict Scripts with caller-derived modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveWrite
def Pass (strict : Bool) (source : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict src) :
    strict = false ∧ ∃ header body ts p, src = script strict (header ++ body) ∧
    headerOK header = true ∧ WhiteLex.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ approved p = true := by
  obtain ⟨mode,ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨mode,h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,approved_iff.mpr run⟩

theorem no_injected_directive (src : String) : ¬ Pass true src := by
  intro h
  cases h.1

end JsProof.Test262.DirectiveWrite
