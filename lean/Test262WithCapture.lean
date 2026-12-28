import Test262WithCaptureRead

/-!
An object environment is required by all profiles, so both are restricted to sloppy Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
def Pass (mode : Mode) (strict : Bool) (source : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧ Observed p

theorem pass_sloppy {mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read mode ts = some p) (ok : check p = true) :
    Pass mode false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {mode strict source} (pass : Pass mode strict source) :
    strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ read mode ts = some p ∧
      family p = mode ∧ check p = true := by
  obtain ⟨s,ts,p,h,d,v⟩ := pass
  exact ⟨s,ts,p,h,d,selected d,check_iff.mpr v⟩

theorem no_strict (mode source) : ¬Pass mode true source := fun h => nomatch h.1

end JsProof.Test262.WithCapture
