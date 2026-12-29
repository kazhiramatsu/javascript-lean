import Test262NumberSpellingRead

/-!
Every successful comparison has an exact conversion and a common result. Any heap with the same primitive-number codec remains unchanged throughout that conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberSpelling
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

theorem Pass.values (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    ∀ q ∈ p.checks, ∃ s x, Spelled p.helper q.actual.arg s ∧ Converts s x ∧
      Expects p.helper q.expected x ∧ Finished p.helper q.note ∧
      (∀ (S : Type) (ops : Strings.Ops S) (h : Heap S), ops.codec = codec →
        Strings.toNumber ops h (.primitive (.text s)) = some (.normal x,h)) := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  refine ⟨ts,p,spell,read,?_⟩
  intro q mem
  obtain ⟨x,⟨s,joined,converted,entered⟩,right,note⟩ := (run q mem).output
  exact ⟨s,x,joined,converted,right,note,fun _ => entered.frame⟩

end JsProof.Test262.NumberSpelling
