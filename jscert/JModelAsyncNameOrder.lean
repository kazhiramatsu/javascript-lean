import JModelAsyncNameFile

/-!
The complete job payloads are forced. A generator returning the stored
function adds a return-value Await before resume. A thrown assignment
skips that Await and sends the rejection directly to resume.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncName
open Test262
open AsyncNamedScope (Report Machine prepare Site Quiescent jobs expectedEvents self
  generatorObject error undef resultObject)

def report (strict : Bool) : Report :=
  (1,if strict then .threwTypeError else .returned .self)

def order (g strict : Bool) : List Job :=
  let start := if g then [(AsyncNamedScope.Tag.start,Async.Outcome.fulfilled generatorObject)] else []
  let wait := if g && !strict then [(AsyncNamedScope.Tag.returnValue,Async.Outcome.fulfilled self)] else []
  let outcome : Async.Outcome :=
    if strict then .rejected error else .fulfilled (if g then resultObject else self)
  start ++ wait ++ [(.resume,outcome),(.done,.fulfilled undef)]

theorem issued (g strict : Bool) :
    ∃ m t, prepare g (report strict) = some m ∧
      Reactions.Runs (fifo g strict (report strict)) m (order g strict) t := by
  cases g <;> cases strict
  · exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.idle rfl))⟩
  · exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.idle rfl))⟩
  · exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.next rfl rfl (.next rfl rfl (.idle rfl))))⟩
  · exact ⟨_,_,rfl,.next rfl rfl (.next rfl rfl (.next rfl rfl (.idle rfl)))⟩

theorem exact_order {W : Type} {w : W} {strict g : Bool} {site : Site}
    {r : Report} {m t : Machine} {seen : List Job}
    (call : Called w strict site r) (start : Started w g r m)
    (drain : QueueComposition.Executes (AsyncFifo.beside (fifo g strict r)) (w,m) seen (w,t)) :
    seen = order g strict ∧ seen.length = jobs g strict ∧ Quiescent t ∧
      t.events = expectedEvents true g strict := by
  obtain ⟨initial,last,begin,actual⟩ := issued g strict
  have same : report strict = r :=
    Option.some.inj ((AsyncNamedScope.perform_eq strict site).symm.trans (called.mp call))
  subst r
  have eq : initial = m := Option.some.inj (begin.symm.trans (started.mp start))
  subst initial
  have ran := (AsyncFifo.frame.mp drain).2
  have matchOrder := (QueueComposition.executes_iff.mp ran).deterministic actual
  obtain ⟨out,s,u,entry,prepared,exec,quiet,events,_⟩ :=
    AsyncNamedScope.async_exact strict g site
  have eqOut := Option.some.inj (entry.symm.trans (called.mp call))
  subst out
  have eqStart := Option.some.inj (prepared.symm.trans (started.mp start))
  subst s
  obtain ⟨js,q,len⟩ := history exec
  obtain ⟨rfl,rfl⟩ := (QueueComposition.executes_iff.mp ran).deterministic q
  exact ⟨matchOrder.1,len,quiet,events⟩

end JsProof.JSCert.Registered.AsyncName
