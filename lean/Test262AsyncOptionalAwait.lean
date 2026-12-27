import Test262AsyncOptionalAwaitRead

/-!
The verdict requires the queue to drain, one successful $DONE
call, and no unhandled rejection. A binding or parse error does not
denote any JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧ (driver p).Passes

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : Optional.lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith Optional.lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem checked {strict source} (ok : Pass strict source) :
    ∃ ts p s js t, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧ Safe p ∧
      AsyncEdge.Execution (driver p) s js t ∧ p.expected = partialSum p.limit ∧
      js.length = p.limit + 2 ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      t.data.compared = [(p.expected,partialSum p.limit)] ∧ t.data.reports = [[]] ∧
      t.data.heap = space p.limit ∧ t.data.count = partialSum p.limit := by
  obtain ⟨ts,p,lexed,parsed,run⟩ := ok
  have expected := (exact_answer p).mp run
  obtain ⟨s,js,t,ran⟩ := run
  exact ⟨ts,p,s,js,t,lexed,parsed,safe parsed,ran,expected,observations ran⟩

theorem replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith Optional.lex strict source ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,run⟩ := ok
  exact ⟨ts,p,lexed,parsed,(check_iff _).mpr run⟩

end JsProof.Test262.OptionalAwait
