import Test262AsyncTicksCorrect

/-!
The harness supplies assert.compareArray, assert.js, sta.js and the async
completion helper in a fresh realm. The accepted syntax has no operation
whose result differs in strict mode. LexedWith retains the actual prefix.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ tokens p, LexedWith lexAll strict effective tokens ∧ parse tokens = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,Program.checked checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p s jobs t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p s jobs t := by
  obtain ⟨ts,p,lex,read,checked⟩ := h
  obtain ⟨s,jobs,t,post⟩ := Program.postcondition checked
  exact ⟨ts,p,s,jobs,t,lex,read,post⟩

end JsProof.Test262.AsyncTicks
