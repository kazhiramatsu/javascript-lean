import JModelAsyncDriver
import Test262AsyncOptionalAwait
import Test262ChainAwait

/-!
Tie the optional access client to its partial sums and per-iteration heap.
A separate awaited chain records each phase and the minimum draining budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ChainClient
open Test262 AsyncDriver
variable {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String}

def loop (w : W) (p : OptionalAwait.Program) :=
  OptionalAwait.Safe p ∧ p.expected = OptionalAwait.partialSum p.limit ∧
  ∃ s js t, AsyncDriver.Path w (OptionalAwait.driver p) s js t ∧
    js.length = p.limit + 2 ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    t.data.compared = [(p.expected,OptionalAwait.partialSum p.limit)] ∧
    t.data.reports = [[]] ∧ t.data.heap = OptionalAwait.space p.limit ∧
    t.data.count = OptionalAwait.partialSum p.limit

theorem optional : OptionalAwait.Pass mode src ↔
    Accepted sys w Optional.lex OptionalAwait.parse mode src (loop w) := by
  rw [accepted_iff]
  constructor
  · intro pass
    obtain ⟨ts,p,s,js,t,lex,parsed,safe,execution,answer,details⟩ :=
      OptionalAwait.checked pass
    exact ⟨ts,p,lex,parsed,safe,answer,s,js,t,path_iff.mpr execution,details⟩
  · rintro ⟨ts,p,lex,parsed,_,_,s,js,t,trace,_⟩
    exact ⟨ts,p,lex,parsed,s,js,t,path_iff.mp trace⟩

def chain (w : W) (p : ChainAwait.Program) :=
  ∃ s js t, AsyncDriver.Path w (ChainAwait.driver p) s js t ∧ p.post t.data ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    js.map ChainAwait.mark = p.phases ∧
    (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
    ∀ budget, (ChainAwait.driver p).run budget = some t ↔ p.phases.length ≤ budget

theorem awaited {helper : Bool} : ChainAwait.Pass helper mode src ↔
    Accepted sys w ChainAwait.lex (ChainAwait.parse helper) mode src (chain w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,parsed,s,js,t,run⟩
    obtain ⟨post,empty,handled,phases,added⟩ := ChainAwait.trace run
    exact ⟨ts,p,lex,parsed,s,js,t,path_iff.mpr run,post,empty,handled,phases,added,
      ChainAwait.exact_budget run⟩
  · rintro ⟨ts,p,lex,parsed,s,js,t,trace,_⟩
    exact ⟨ts,p,lex,parsed,s,js,t,path_iff.mp trace⟩

end JsProof.JSCert.Registered.ChainClient
