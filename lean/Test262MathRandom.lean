import Test262MathRandomRead

/-!
Whole script lexical evidence, parsed syntax and semantic execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRandom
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

theorem Pass.safety (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p ∧
      ∀ stream, Ranged stream → ∀ f, ∃ events, Walk p f stream 0 none events
        (some (stream (p.bound-1))) ∧ events.length = p.bound ∧
          ∀ n, n < p.bound → (stream n).isFinite = true ∧ throws (stream n) = false := by
  obtain ⟨ts,p,bound,read,run⟩ := ok
  refine ⟨ts,p,bound,read,run,?_⟩
  intro stream ranged f
  refine ⟨_,run.universal stream ranged f,history_count,?_⟩
  intro n _
  exact ((body_iff (display:=f) (p:=p) (n:=n) (out:=trace p f n (stream n))).mpr ⟨ranged n,run.expected,rfl⟩).no_throw

end JsProof.Test262.MathRandom
