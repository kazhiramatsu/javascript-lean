import Test262AsyncYieldFlowRead
import Test262AsyncYieldFlowPost

/-!
Source-bound Script results. Every accepted client receives its ordered result, with one successful completion, no residual rejection, and the exact job budget. A final suspended generator is distinguished from an unresolved next request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
def Pass (ctor strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
    helper p.body = ctor ∧ (driver p).Passes

theorem pass {src header body : String} {ts : Tokens} {p : Program} {ctor}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : check ctor p = true) (strict : Bool) : Pass ctor strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,check_iff.mp ok⟩

theorem Pass.replay {ctor strict source} (h : Pass ctor strict source) :
    ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ check ctor p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ok⟩

theorem Pass.fifo {ctor strict source} (h : Pass ctor strict source) :
    ∃ ts p s js t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      helper p.body = ctor ∧ Executed p s js t ∧
      (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      (∀ fuel, (driver p).run fuel = some t ↔ budget p ≤ fuel) ∧
      js.map mark = order p.body ∧
      t.data.delivered = replies p.body ∧ t.data.observed = replies p.body ∧
      t.data.done = [undef] ∧ t.data.suspended = suspended p.body ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] := by
  obtain ⟨ts,p,lex,read,flag,s,js,t,run⟩ := h
  exact ⟨ts,p,s,js,t,lex,read,flag,run,run.queue,exact_fuel run,execution run⟩

end JsProof.Test262.AsyncYieldFlow
