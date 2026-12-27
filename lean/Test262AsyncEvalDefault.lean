import Test262AsyncEvalDefaultClient
import Test262AsyncEvalDefaultPost

/-!
Sloppy Script certificates. Successful executions carry the decoded declaration, the named binding conflict, the uninitialized parameter and the exact synchronous or asynchronous observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncEvalDefault
def Pass (promise : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll false source ts ∧ parse promise ts = some p ∧ Verified promise p

theorem pass {src header body : String} {ts : Tokens} {p : Program} {promise}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse promise ts = some p)
    (ok : check promise p = true) : Pass promise (script false src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens false,read,check_iff.mp ok⟩

theorem Pass.replay {promise source} (h : Pass promise source) :
    ∃ ts p, LexedWith lexAll false source ts ∧ parse promise ts = some p ∧
      check promise p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,check_iff.mpr ok⟩

theorem Pass.conflict {promise source} (h : Pass promise source) :
    ∃ ts p d, LexedWith lexAll false source ts ∧ parse promise ts = some p ∧
      p.fn.promise = promise ∧ p.fn.names.Nodup ∧
      AsyncEvalParams.lookup p.fn.current p.fn.frame = some .uninitialized ∧
      inner p.fn.text = some d ∧ Parsed p.fn.text d ∧ d.name ∈ p.fn.names ∧
      ScopeEval.Clash d.name p.fn.interval ∧
      ScopeEval.Instantiated false p.fn.interval d.name .syntaxError ∧
      (∀ old rhs, invoke p.fn old ⟨d.name,rhs⟩ = early p.fn old) ∧
      p.expected = .syntax ∧ p.count = 0 := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  obtain ⟨d,blocked⟩ := ok.blocked
  exact ⟨ts,p,d,lex,read,ok.mode,ok.unique,ok.default_uninitialized,blocked⟩

theorem Pass.execution {promise source} (h : Pass promise source) :
    ∃ ts p d s js t, LexedWith lexAll false source ts ∧ parse promise ts = some p ∧
      inner p.fn.text = some d ∧
      AsyncEdge.Execution (driver (client p d)) s js t ∧
      (∃ more, js = s.tasks.queue ++ more ∧ Async.Change s.tasks t.tasks more) ∧
      js.map Prod.fst = (success promise).path ∧ t.data = success promise ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ n, (driver (client p d)).run n = some t ↔ jobs promise ≤ n := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  obtain ⟨d,nested,s,js,t,run⟩ := ok.execution
  refine ⟨ts,p,d,s,js,t,lex,read,nested,run,run.queue,?_⟩
  rw [← ok.mode]
  exact observer run

end JsProof.Test262.AsyncEvalDefault
