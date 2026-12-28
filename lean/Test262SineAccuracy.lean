import Test262SineAccuracyParse

/-!
A classification of both outcomes on the complete Script. A threshold classification never gives a test pass in the absence of a numerical hypothesis.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SineAccuracy
open SineClosure (Approx)

structure Classifies (strict : Bool) (i : Approx) : Prop where
  witness : ∃ t, Trace i t ∧ run i strict = some (finish t) ∧
    (finish t).after.own (GeneratorMeta.key "derivative") =
      some (.data (.object 7) true true false)
  success : (∃ t, run i strict = some ⟨t,.normal,global⟩) ↔ Condition i
  rejected : (∃ t, run i strict = some ⟨t,.test262Error,global⟩) ↔
      ∃ t, Trace i t ∧ t.gap ≠ .nan ∧ limit.rank ≤ (absolute t.gap).rank

def Diagnostic (strict : Bool) (src : String) :=
  ∃ ts, LexedWith lex strict src ts ∧ script ts = some [] ∧
    ∀ i, Classifies strict i

theorem fullyClassified (strict : Bool) (i : Approx) : Classifies strict i := by
  obtain ⟨t,tr,_⟩ := total i
  exact ⟨⟨t,tr,result tr,(registered t).1⟩,normal_iff i strict,thrown_iff i strict⟩

theorem classify {raw header body : String} {ts}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : matchesScript ts = true) (strict : Bool) :
    Diagnostic strict (JsProof.Test262.script strict raw) :=
  ⟨ts,lexedWith lex bind comment tokens strict,(matches_iff ts).mp parsed,
    fullyClassified strict⟩

theorem replay {strict src} (ok : Diagnostic strict src) :
    ∃ ts, LexedWith lex strict src ts ∧ matchesScript ts = true := by
  obtain ⟨ts,tokens,all,_⟩ := ok
  exact ⟨ts,tokens,(matches_iff ts).mpr all⟩

end JsProof.Test262.SineAccuracy
