import Test262NumericPrefixRead

/-!
The result at every source assertion is independent of any choice on the
approximation branches of parseInt. Unsupported successful radices cannot
enter this profile, even if a concrete processor returns the expected value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericPrefix
open JsProof.Values JsProof.Objects

def approved (p : Program) := checked reject p

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ ∀ policy, Effects policy p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,universal_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,all⟩ := ok
  exact ⟨ts,p,spelling,read,universal_iff.mpr all⟩

theorem Pass.answers (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.probes ≠ [] ∧
    ∀ q ∈ p.probes, ∃ y, ∀ policy, q.actual.Effect policy y ∧ q.expected.Effect policy y := by
  obtain ⟨ts,p,spelling,read,all⟩ := ok
  obtain ⟨nonempty,raw⟩ := all reject
  refine ⟨ts,p,spelling,read,nonempty,?_⟩
  intro q mem
  obtain ⟨y,a,b⟩ := raw q mem
  refine ⟨y,fun pol => ⟨Invoked.every a pol,?_⟩⟩
  cases eq : q.expected with
  | number _ => rw [eq] at b;exact b
  | call _ => rw [eq] at b;exact Invoked.every b pol

end JsProof.Test262.NumericPrefix
