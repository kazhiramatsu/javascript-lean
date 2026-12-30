import Test262SmSuperEvalTrace

/-!
Certify inherited accessor and method effects of these two class programs, including direct eval with the caller's method environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
def approved : Program → Bool
  | .getters a => Getter.check a
  | .exercise p => Drive.check p

def Runs : Program → Prop
  | .getters a => Getter.Trace a ∧ Getter.Checks a
  | .exercise p => Drive.Trace p

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | getters a => exact Getter.check_iff
  | exercise p => exact Drive.check_iff

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperEval
