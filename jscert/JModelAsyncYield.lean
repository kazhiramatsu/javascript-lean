import JModelAsyncDriver
import Test262AsyncYieldTicks
import Test262AsyncYieldMethod
import Test262AsyncYieldFlow

/-!
Record client-visible replies separately from the internal request
history. Empty jobs at the end can coexist with a suspended generator.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldClients
open Test262 AsyncDriver
variable {W Q R : Type} {sys : Flow.System W Q R} {w : W} {mode : Bool} {src : String}

def tickResult (w : W) (p : AsyncYieldTicks.Program) :=
  ∃ s js t, AsyncDriver.Path w (AsyncYieldTicks.driver p) s js t ∧
    js.map Prod.fst = AsyncYieldTicks.history p.form ∧
    t.data = AsyncYieldTicks.finalData p.form AsyncYieldTicks.undef ∧
    (AsyncYieldTicks.labels p.form).map AsyncYieldTicks.Tag.text = p.expected ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ fuel, (AsyncYieldTicks.driver p).run fuel = some t ↔ AsyncYieldTicks.budget p.form ≤ fuel

theorem ticks :
    AsyncYieldTicks.Pass mode src ↔
      Accepted sys w AsyncYieldTicks.lexAll AsyncYieldTicks.parse mode src (tickResult w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,s,js,t,ok⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mpr ok,AsyncYieldTicks.execution ok⟩
  · rintro ⟨ts,p,lex,read,s,js,t,ok,_⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mp ok⟩

def methodResult (w : W) (p : AsyncYieldMethod.Program) :=
  ∃ s js t, AsyncDriver.Path w (AsyncYieldMethod.driver p) s js t ∧
    js.map Prod.fst = AsyncYieldMethod.history p.form ∧
    t.data = AsyncYieldMethod.finalData p.form AsyncYieldMethod.undef ∧
    AsyncYieldMethod.observations p.form = p.expected ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
    ∀ fuel, (AsyncYieldMethod.driver p).run fuel = some t ↔ AsyncYieldMethod.budget p.form ≤ fuel

theorem method :
    AsyncYieldMethod.Pass mode src ↔
      Accepted sys w AsyncYieldMethod.lexAll AsyncYieldMethod.parse mode src (methodResult w) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,s,js,t,ok⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mpr ok,AsyncYieldMethod.execution ok⟩
  · rintro ⟨ts,p,lex,read,s,js,t,ok,_⟩
    exact ⟨ts,p,lex,read,s,js,t,path_iff.mp ok⟩

def flowResult (w : W) (p : AsyncYieldFlow.Program) :=
  ∃ s js t, AsyncDriver.Path w (AsyncYieldFlow.driver p) s js t ∧
    js.length = AsyncYieldFlow.budget p ∧ js.map AsyncYieldFlow.mark = AsyncYieldFlow.order p.body ∧
    t.data.delivered = AsyncYieldFlow.replies p.body ∧
    t.data.observed = AsyncYieldFlow.replies p.body ∧
    t.data.done = [AsyncYieldFlow.undef] ∧ t.data.suspended = AsyncYieldFlow.suspended p.body ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = []

theorem requests {ctor : Bool} :
    AsyncYieldFlow.Pass ctor mode src ↔
      Accepted sys w AsyncYieldFlow.lexAll AsyncYieldFlow.parse mode src
        (fun p => AsyncYieldFlow.helper p.body = ctor ∧ flowResult w p) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,helper,s,js,t,ok⟩
    exact ⟨ts,p,lex,read,helper,s,js,t,path_iff.mpr ok,AsyncYieldFlow.job_count ok,
      AsyncYieldFlow.execution ok⟩
  · rintro ⟨ts,p,lex,read,helper,s,js,t,ok,_⟩
    exact ⟨ts,p,lex,read,helper,s,js,t,path_iff.mp ok⟩

end JsProof.JSCert.Registered.YieldClients
