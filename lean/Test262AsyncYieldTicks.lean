import Test262AsyncYieldTicksRead
import Test262AsyncYieldTicksPost

/-!
Complete Script bindings for either mode. The active comparison is the only source of acceptance or rejection for a well-formed member of this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ (driver p).Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩

theorem Pass.replay {strict source} (h : Pass strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ok⟩

theorem Pass.fifo {strict source} (h : Pass strict source) :
    ∃ ts p s js t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Executed p s js t ∧
      (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      js.map Prod.fst = history p.form ∧
      t.data = finalData p.form undef ∧
      (labels p.form).map Tag.text = p.expected ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ fuel, (driver p).run fuel = some t ↔ budget p.form ≤ fuel := by
  obtain ⟨ts,p,lex,read,s,js,t,run⟩ := h
  exact ⟨ts,p,s,js,t,lex,read,run,run.queue,execution run⟩

theorem order_iff {src hdr body : String} {ts : Tokens} {p : Program}
    (bind : src = hdr ++ body) (comment : headerOK hdr = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p) :
    check p = true ↔ (labels p.form).map Tag.text = p.expected ∧
      ∀ strict, Pass strict (script strict src) := by
  constructor
  · intro h
    exact ⟨(passes_iff p).mp (check_iff.mp h),pass bind comment tokens read h⟩
  · exact fun h => check_iff.mpr ((passes_iff p).mpr h.1)

end JsProof.Test262.AsyncYieldTicks
