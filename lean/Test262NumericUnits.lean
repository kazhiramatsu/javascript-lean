import Test262NumericUnitsRead

/-!
Both profiles check the full script against a syntactic class with a proved execution theorem for every input code unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open NumericPrefix (Policy)

def Pass (k : Kind) (strict : Bool) (source : String) :=
  ∃ ts, LexedWith lex strict source ts ∧ parse ts = some k ∧
    (∀ p, Assumes k p → ∀ out value, Executes k p out value ↔
      out = state k 65536 ∧ value = .undef) ∧
    Executes k NumericPrefix.literal (state k 65536) .undef ∧
    (k = .integer → ∀ out value, ¬ Executes k NumericPrefix.reject out value)

theorem verified {raw header body : String} {ts k}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some k) (strict : Bool) :
    Pass k strict (script strict raw) := by
  refine ⟨ts,lexedWith lex bind comment tokens strict,parsed,
    fun _ exact _ _ => run exact,(run (literal _)).mpr ⟨rfl,rfl⟩,?_⟩
  rintro rfl _ _ bad
  exact conditional bad

theorem Pass.replay (ok : Pass k strict source) :
    ∃ ts, LexedWith lex strict source ts ∧ parse ts = some k := by
  obtain ⟨ts,source,read,_⟩ := ok
  exact ⟨ts,source,read⟩

theorem Pass.unconditional (ok : Pass .floating strict source) (p : Policy) :
    Executes .floating p ⟨65536,65526,0,0,none,none,none⟩ .undef := by
  obtain ⟨_,_,_,all,_⟩ := ok
  exact (all p True.intro _ _).mpr ⟨rfl,rfl⟩

theorem Pass.under_exact (ok : Pass .integer strict source) {p : Policy} (exact : p 36 71 = some 71) :
    Executes .integer p ⟨65536,65474,0,0,none,none,none⟩ .undef := by
  obtain ⟨_,_,_,all,_⟩ := ok
  exact (all p exact _ _).mpr ⟨rfl,rfl⟩

end JsProof.Test262.NumericUnits
