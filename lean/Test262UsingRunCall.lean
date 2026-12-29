import Test262UsingRunSelect
import Test262ResourceEffectAwait

/-!
A lexical disposal awaits the promise belonging to the call itself. It does not insert another asynchronous stack.disposeAsync() call. Each resumed callback is the next and only job in this restricted FIFO; other runnable jobs are outside the fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingRun
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)
open ResourceQueue (subscribe handler)
abbrev Queue := ResourceQueue.State

structure Answer where
  result : Saved
  heap : World
  waited : Bool

def settle (id : Nat) (s : Queue) : Option Answer := do
  guard (s.jobs.queue.isEmpty)
  let u ← subscribe s id (.dispose id)
  let [(ix,r)] := u.jobs.queue | none
  guard (handler u.handlers ix = some (.dispose id))
  guard u.jobs.unhandled.isEmpty
  let a ← ResourceEffect.Jobs.unpack r
  return ⟨a,(u.save {u.jobs with queue:=[]}).world,true⟩

inductive Awaited (id : Nat) (s : Queue) : Answer → Prop where
  | resume : s.jobs.queue = [] → subscribe s id (.dispose id) = some u →
      u.jobs.queue = [(index,r)] → handler u.handlers index = some (.dispose id) →
      u.jobs.unhandled = [] → ResourceEffect.Jobs.unpack r = some result →
      Awaited id s ⟨result,(u.save {u.jobs with queue:=[]}).world,true⟩

theorem awaited {id s a} (ok : settle id s = some a) : Awaited id s a := by
  obtain ⟨_,calm,rest⟩ := unpack ok
  obtain ⟨u,listened,rest⟩ := unpack rest
  cases q : u.jobs.queue with
  | nil => rw [q] at rest;cases rest
  | cons hd tail =>
    obtain ⟨i,r⟩ := hd
    cases tail with
    | cons => rw [q] at rest;cases rest
    | nil =>
      rw [q] at rest
      obtain ⟨_,dispatched,rest⟩ := unpack rest
      obtain ⟨_,quiet,rest⟩ := unpack rest
      obtain ⟨_,result,last⟩ := unpack rest
      cases last
      exact .resume (List.isEmpty_iff.mp (guarded calm)) listened q (gate.mp dispatched)
        (List.isEmpty_iff.mp (guarded quiet)) result

def invoke (env : Env) (k : Family) (item : Ticket) (h : World) : Option Answer := do
  match k with
  | .sync =>
    let method ← Resources.syncCall item.entry
    let (r,t) ← ResourceEffect.sync env method h
    return ⟨r,t,false⟩
  | .async =>
    let (response,q) ← ResourceEffect.Jobs.invoke env item.call item.wrapped {world:=h}
    match response with
    | .waitFor id => settle id q
    | .inlineError e => return ⟨.error e,q.world,false⟩

inductive Called (env : Env) (k : Family) (item : Ticket) (h : World) : Answer → Prop where
  | synchronous : k = .sync → Resources.syncCall item.entry = some item.call →
      ResourceEffect.sync env item.call h = some (r,t) → Called env k item h ⟨r,t,false⟩
  | thrown : k = .async →
      ResourceEffect.Jobs.invoke env item.call item.wrapped {world:=h} = some (.inlineError e,q) →
      Called env k item h ⟨.error e,q.world,false⟩
  | deferred : k = .async →
      ResourceEffect.Jobs.invoke env item.call item.wrapped {world:=h} = some (.waitFor token,q) →
      Awaited token q result → Called env k item h result

theorem Ticket.direct {item : Ticket} {c}
    (h : Resources.syncCall item.entry = some c) : c = item.call := by
  cases item with
  | mk i f wrapped => cases wrapped <;> cases h; rfl

theorem Ticket.async_head (item : Ticket) (rest : List Ticket) (saved : Saved) (waited : Bool) :
    Resources.next ⟨(item::rest).map Ticket.entry,saved,false,waited⟩ =
      .call item.call item.wrapped ⟨rest.map Ticket.entry,saved,false,waited⟩ := by
  cases item with
  | mk i f wrapped => cases wrapped <;> rfl

theorem called {env k item h result} (ok : invoke env k item h = some result) :
    Called env k item h result := by
  cases k with
  | sync =>
    obtain ⟨method,dispatch,rest⟩ := unpack ok
    cases Ticket.direct dispatch
    obtain ⟨⟨r,t⟩,exec,last⟩ := unpack rest
    cases last
    exact .synchronous rfl dispatch exec
  | async =>
    obtain ⟨⟨reply,q⟩,exec,last⟩ := unpack ok
    cases reply with
    | inlineError => cases last; exact .thrown rfl exec
    | waitFor => exact .deferred rfl exec (awaited last)

end JsProof.Test262.UsingRun
