import Test262GeneratorResourceJobs

/-!
Quantify over both stored values and all three method-selection
paths. The pending second next settles only after the disposer and
the corresponding Await if present. No job budget is part of the
normal-completion predicate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)
open AsyncGeneratorRequests (Buffer)
open AsyncGeneratorQueue (Response)
open AsyncGeneratorBrand (Phase)

def actions : Mode → List Event
  | .sync => [.yielded,.first 2,.released,.last 5,.report 4]
  | _ => [.yielded,.first 2,.released,.disposed,.last 5,.report 4]

def Closed (m : Mode) (b v : Bool) (t : Actor) :=
  t.fr = final m v [b,b,b,v] ∧ t.phase = .completed ∧ t.tasks.queue = [] ∧
  t.tasks.unhandled = [] ∧ t.requests.issued = [2,5] ∧ t.requests.pending = [] ∧
  t.requests.delivered = [(2,answer false),(5,answer true)] ∧
  t.tasks.lookup 2 = some (.settled ((answer false).result 2)) ∧
  t.tasks.lookup 5 = some (.settled ((answer true).result 5)) ∧
  t.history = actions m ∧ t.reports = [[]]

theorem initial_wait (m : Mode) (b : Bool) :
    ∃ s, begin m b = some s ∧ s.fr = live m b [b] ∧ s.phase = .executing ∧
      s.requests.pending = [2] ∧ s.tasks.queue = [(.yielded,undefined)] ∧
      s.tasks.lookup 2 = some (.pending [.first 2]) := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem first_result (m : Mode) (b v : Bool) :
    ∃ s, wait m v 1 (begin m b) = some s ∧ s.fr = live m b [b] ∧ s.phase = .yielded ∧
      s.requests.delivered = [(2,answer false)] ∧
      s.tasks.queue = [(.first 2,(answer false).result 2)] := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem still_live (m : Mode) (b v : Bool) :
    ∃ s, wait m v 2 (begin m b) = some s ∧ s.fr = live m b [b,b,b] ∧ s.phase = .executing ∧
      s.requests.pending = [5] ∧ s.tasks.queue = [(.released,undefined)] ∧
      s.tasks.lookup 5 = some (.pending [.last 5]) := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sync_exit (b v : Bool) :
    ∃ s, wait .sync v 3 (begin .sync b) = some s ∧ s.fr = final .sync v [b,b,b] ∧
      s.phase = .completed ∧ s.tasks.queue = [(.last 5,(answer true).result 5)] :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem awaits_exit (m : Mode) (waits : m.kind = .async) (b v : Bool) :
    ∃ s, wait m v 3 (begin m b) = some s ∧ s.fr = final m v [b,b,b] ∧
      s.phase = .executing ∧ s.tasks.queue = [(.disposed,undefined)] ∧
      s.tasks.lookup 5 = some (.pending [.last 5]) := by
  cases m with
  | sync => cases waits
  | direct | adapted => exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem completed (m : Mode) (b v : Bool) :
    ∃ t, process m b v = some t ∧ Closed m b v t := by
  cases m <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem executed (m : Mode) (b v : Bool) :
    ∃ s t, begin m b = some s ∧ Run m v s (duration m) t ∧ Closed m b v t := by
  obtain ⟨s,beginning,_⟩ := initial_wait m b
  obtain ⟨t,out,post⟩ := completed m b v
  rw [process,beginning] at out
  exact ⟨_,_,beginning,run_iff.mp out,post⟩

end JsProof.Test262.GeneratorResource
