import Test262AsyncInterleavedRead

/-!
The source theorem includes both modes, ordinary native promise
execution and every visible assertion and host notification. The
projection checker is erased from the target run of checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
def Pass (strict : Bool) (source : String) :=
  ∃ ts p s js t, LexedWith lex strict source ts ∧ parse ts = some p ∧
    Execution p s js t

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨s,js,t,ran⟩ := (check_iff p).mp ok
  exact ⟨ts,p,s,js,t,lexedWith lex bind comment tokens strict,parsed,ran⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts p s js t, LexedWith lex strict source ts ∧ parse ts = some p ∧
      launch p = some s ∧ Reactions.Runs (concrete p) s js t ∧
      (∀ n, p.flavor = .walk n → visible js = schedule n) ∧
      ordered p.flavor js = true ∧ t.data.actual = p.expected ∧
      t.data.checked = [p.expected] ∧ t.data.reports = [[.scalar .undef]] ∧
      t.tasks.unhandled = [] ∧ t.tasks.queue = [] ∧
      ∀ i, i < t.tasks.fresh → ∃ q, t.tasks.lookup i = some (.settled q) := by
  obtain ⟨ts,p,s,js,t,lexed,parsed,run⟩ := ok
  exact ⟨ts,p,s,js,t,lexed,parsed,run.1,erase run.2.1,fun _ k => (run.walk k).1,
    (details run).2.1,run.observations.2⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,s,js,t,lexed,parsed,run⟩ := ok
  exact ⟨ts,p,lexed,parsed,(check_iff _).mpr ⟨s,js,t,run⟩⟩

end JsProof.Test262.Interleaved
