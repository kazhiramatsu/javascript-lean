import Test262EvalBuiltinRead

/-!
Whole-source and mode-specific runs. The private-name source is uniquely fixed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalBuiltin
open JsProof.Values JsProof.Objects
open GeneratorMeta (V Store World Role fn key num str)

def Pass (profile : Profile) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs profile strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved profile p = true) (strict : Bool) :
    Pass profile strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass profile strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved profile p = true := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

theorem Pass.private_source (ok : Pass .direct strict source) :
    ∃ ts, LexedWith lex strict source ts ∧
      parse ts = some (.invalidPrivate (GeneratorMeta.ascii "o.#f")) ∧
      privateEval (GeneratorMeta.ascii "o.#f") [] localObject.2 = some (.syntaxError,localObject.2) := by
  obtain ⟨ts,p,spell,read,tag,observed⟩ := ok
  cases p <;> try cases tag
  rw [syntax_iff.mp observed] at read
  exact ⟨ts,spell,read,rfl⟩

end JsProof.Test262.EvalBuiltin
