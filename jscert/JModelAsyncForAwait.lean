import JModelAsyncDriver
import Test262AsyncHead
import Test262AsyncNull

/-!
The two for-await drivers start from different resources. Source
safety is derived from their parsers. The FIFO execution witnesses the
entire ordered assignment list or a single iteration with no returned
method, including the original arguments at all three call sites.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ForAwaitClients
open Test262 AsyncDriver
variable {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String}

def headResult (w : W) (p : AsyncHead.Program) :=
  ∃ s jobs t, AsyncDriver.Path w p.driver s jobs t ∧
    t.data.written = p.values ∧ t.data.slot = p.values.getLast? ∧
    p.values.getLast? = p.expected ∧ jobs.map AsyncHead.mark = AsyncHead.schedule p.values ∧
    t.data.phase = .reported Async.undef ∧
    ∀ n, p.driver.run n = some t ↔ p.budget ≤ n

theorem head :
    AsyncHead.Pass mode src ↔
      Accepted sys w AsyncHead.lexAll AsyncHead.parse mode src (headResult w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,s,js,t,ok⟩
    have post := AsyncHead.effects (AsyncHead.parse_safe read) ok
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mpr ok,post.writes,post.finalSlot,
      post.asserted,post.trace,post.notified,post.exactFuel⟩
  · rintro ⟨ts,p,lex,read,s,js,t,ok,_⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mp ok⟩

def absentResult (w : W) (p : AsyncNull.Program) :=
  ∃ s jobs t, AsyncDriver.Path w p.driver s jobs t ∧ s.data = .pulling (AsyncNull.opened p {}) ∧
    t.data = .notified (AsyncNull.summary p) Async.undef ∧
    (p.getter = .null ∨ p.getter = .undef) ∧
    (AsyncNull.summary p).heap.extra.iterations = 1 ∧
    (AsyncNull.summary p).heap.extra.writes = 1 ∧
    (AsyncNull.summary p).heap.extra.calls =
      [⟨2,.object 0,[]⟩,⟨3,.object 1,[]⟩,⟨5,.object 1,[]⟩] ∧
    jobs = [(.resume,AsyncNull.ready),(.helper,Async.unitResult)]

theorem absent :
    AsyncNull.Pass mode src ↔
      Accepted sys w AsyncNull.lexAll AsyncNull.parse mode src (absentResult w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,s,js,t,ok⟩
    have post := AsyncNull.effects (AsyncNull.parse_safe read) ok
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mpr ok,post.initial,post.final,post.method,
      post.iterations,post.gets,post.calls,post.trace⟩
  · rintro ⟨ts,p,lex,read,s,js,t,ok,_⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mp ok⟩

end JsProof.JSCert.Registered.ForAwaitClients
