import Test262NumericRadixRead

/-!
Conditional adapter for source-equivalent assertions. A rejecting policy is a conservative verification boundary, not the behavior of an engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
/-- Conditional statement for observation profiles. No unqualified result is
asserted for a discretionary radix. -/
def Pass (strict : Bool) (source : String) :=
  ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ Good a ∧
    (∀ p, Assumes a p → ∀ out, Executes a p out ↔ out = ⟨.undef,a.counter⟩) ∧
    Executes a NumericPrefix.literal ⟨.undef,a.counter⟩ ∧
    (∀ out, ¬ Executes a NumericPrefix.reject out)

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  have good := approved_iff.mp ok
  exact ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,good,
    fun _ a _ => effects good a,
    (effects good (exact_choice p)).mpr rfl,fun _ => refuses_reject good⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spell,read,good,_⟩ := ok
  exact ⟨ts,p,spell,read,approved_iff.mpr good⟩

theorem Pass.requires_policy (ok : Pass strict source) :
    ∃ ts a e, LexedWith lex strict source ts ∧ parse ts = some a ∧
      a.event 3 = some e ∧ e.r = 3 ∧ e.call.eval NumericPrefix.reject = none ∧
        e.call.eval NumericPrefix.literal = some (signed e.neg e.n) := by
  obtain ⟨ts,a,spell,read,good,_⟩ := ok
  obtain ⟨e,facts⟩ := discretionary good
  exact ⟨ts,a,e,spell,read,facts⟩

end JsProof.Test262.NumericRadix
