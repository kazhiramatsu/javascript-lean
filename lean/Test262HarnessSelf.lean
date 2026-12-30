import Test262HarnessSelfRead

/-!
Self-tests of assert.js and sta.js in both Script modes. Each proof
includes the exact spelling, a nonempty set of assertions and a trace in
the projected initial realm. Deliberate assertion failures need a matching
throw, completed catch and the updated outer binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    (p.top ++ p.nested.getD []).any Statement.tests = true ∧ Runs strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  refine ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,?_,sound ok strict⟩
  rw [approved,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.1

theorem guarded_handler {strict sign c s u}
    (ok : Step strict s (.protectedCall sign c) u) :
    TryFlow.Execution .undef (c.run strict) (some (handler strict sign)) none s
      (.normal (some .undef),u) ∧ fetch strict "threw" u = some (flag true) := by
  cases ok with
  | handled h => exact h.2.2

theorem no_false_positive {strict sign c s u}
    (ok : Step strict s (.protectedCall sign c) u)
    (t : World) (v : Option V) : c.run strict s ≠ some (.normal v,t) := by
  cases ok with
  | handled h =>
    obtain ⟨_,_,body,_⟩ := h.2.1
    rw [body]
    intro eq
    cases eq

end JsProof.Test262.HarnessSelf
