import Test262UsingSuspendTurns

/-!
At final await resumption the resource is disposed once. The worker promise cannot settle until a direct async disposer or its synchronous fallback wrapper has been awaited. The final assertion group runs on the caller job. The top-level helper receives one successful completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSuspend
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open UsingRun (Ticket)

def departure (p : Program) (r : Actors) (f : Frame) : Option Frame := do
  let t ← pop 3 f
  let answer ← UsingRun.dispose t.env p.kind [r.item] (.ok .undef) t.heap
  let .ok .undef := answer.1 | none
  resolve r.output 4 {t with heap:=answer.2}

def Departed (p : Program) (r : Actors) (f u : Frame) : Prop :=
  ∃ t h, Head 3 f t ∧
    UsingRun.Disposed t.env p.kind [r.item] (.ok .undef) t.heap [r.item.call] (.ok .undef,h) ∧
    Resolved r.output 4 {t with heap:=h} u

theorem departed {p r f u} (ok : departure p r f = some u) : Departed p r f u := by
  obtain ⟨t,first,rest⟩ := unpack ok
  obtain ⟨⟨ans,h⟩,ended,last⟩ := unpack rest
  cases ans with
  | error => cases last
  | ok v =>
    cases v with
    | primitive d =>
      cases d <;> try cases last; done
      exact ⟨t,h,head first,UsingRun.disposed ended,resolved last⟩
    | _ => cases last

def observe (p : Program) (f : Frame) : Option Frame := do
  let t ← pop 4 f
  let u ← snapshot afterC t
  let v ← ResourceEffect.run p.assertions u
  resolve 0 5 v

def Observed (p : Program) (f out : Frame) : Prop :=
  ∃ t u v, Head 4 f t ∧ Recorded afterC t u ∧ ResourceEffect.Trace p.assertions u v ∧
    Resolved 0 5 v out

theorem observed {p f out} (ok : observe p f = some out) : Observed p f out := by
  obtain ⟨t,first,rest⟩ := unpack ok
  obtain ⟨u,snap,rest⟩ := unpack rest
  obtain ⟨v,ran,last⟩ := unpack rest
  exact ⟨t,u,v,head first,unpack snap,ResourceEffect.executed ran,resolved last⟩

def report (f : Frame) : Option World := do
  let t ← pop 5 f
  let some (.pending []) := (jobs t).lookup 5 | none
  let h ← ResourcePromise.finish 5 ResourcePromise.success t.heap
  guard h.extra.store.jobs.queue.isEmpty
  guard h.extra.store.jobs.unhandled.isEmpty
  return h

def Reported (f : Frame) (h : World) : Prop :=
  ∃ t, Head 5 f t ∧ (jobs t).lookup 5 = some (.pending []) ∧
    ResourcePromise.finish 5 ResourcePromise.success t.heap = some h ∧
    h.extra.store.jobs.queue = [] ∧ h.extra.store.jobs.unhandled = []

theorem reported {f h} (ok : report f = some h) : Reported f h := by
  obtain ⟨t,first,rest⟩ := unpack ok
  cases hit : (jobs t).lookup 5 <;> rw [hit] at rest
  · cases rest
  case some promise =>
    cases promise with
    | settled => cases rest
    | pending waits =>
      cases waits with
      | cons => cases rest
      | nil =>
        obtain ⟨u,ready,rest⟩ := unpack rest
        obtain ⟨_,empty,rest⟩ := unpack rest
        obtain ⟨_,clean,last⟩ := unpack rest
        cases last
        exact ⟨t,head first,hit,ready,List.isEmpty_iff.mp (guarded empty),
          List.isEmpty_iff.mp (guarded clean)⟩

end JsProof.Test262.UsingSuspend
