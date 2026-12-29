import Test262MathNaNRead

/-!
Whole script lexical evidence, parsed syntax and semantic execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathNaN
open JsProof.Values JsProof.Objects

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
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr run⟩

def Program.assertions (p : Program) := if p.kind = .angle then 14 else 162

theorem Runs.report (ok : Runs p) :
    (log p.kind p.entries.vector).length = p.assertions ∧
    ∀ args ∈ log p.kind p.entries.vector, Success p.kind args ∧ PrintableList args := by
  refine ⟨?_,fun _ hit => ⟨ok.2.1.success hit,note p.kind ok.2.2 hit⟩⟩
  rw [log_count,Program.assertions]
  split <;> rfl

theorem Pass.calls (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      (log p.kind p.entries.vector).length = p.assertions ∧
      ∀ args ∈ log p.kind p.entries.vector, Success p.kind args ∧ PrintableList args := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  exact ⟨ts,p,spell,read,run.report⟩

end JsProof.Test262.MathNaN
