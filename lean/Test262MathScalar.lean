import Test262MathScalarRead

/-!
Whole script lexical evidence, parsed syntax and semantic execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathScalar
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

theorem Checked.each (ok : Checked p) (member : a ∈ p) : Executes a.call a.expected := by
  induction ok with
  | done => cases member
  | step op yes _ ih =>
    cases member with
    | head => exact (Number.sameValue_iff _ _).mp yes ▸ op
    | tail _ later => exact ih later

theorem Pass.each (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.isEmpty = false ∧
      ∀ a ∈ p, Executes a.call a.expected := by
  obtain ⟨ts,p,spell,read,nonempty,run⟩ := ok
  exact ⟨ts,p,spell,read,nonempty,fun _ => run.each⟩

end JsProof.Test262.MathScalar
