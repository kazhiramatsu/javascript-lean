import JModelIteratorProxyGuard

/-!
Characterize the full proxy guard and expose its failure order through two concrete executions on consecutive heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProxyGate
open Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
open Iteration (Record)
open Iteration.Guard (Context Edition Need Limit)
open IteratorGate (Checked validate validate_eq)
open IteratorReturn (Result optional optional_eq)
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey)
variable {S : Type} {px : Proxies.Hooks S} {ctx : Context S} {i : ObjectId}
  {h t : Heap S} {ed : Edition} {arg : Objects.Value} {need : Need}
variable {read : Reader S} {r : Checked}

def enter (ctx : Context S) (i : ObjectId) (read : Reader S)
    (ed : Edition) (need : Need) (arg : Objects.Value) : Code (Heap S) Checked :=
  (validate ctx ed arg need).bind (follow ctx i read)

theorem enter_eq (ok : Reads px ctx i read) (ed : Edition) (need : Need)
    (arg : Objects.Value) (h : Heap S) :
    effect (enter ctx i read ed need arg) h = Iteration.ProxyGuard.enter px ctx ed need h arg i := by
  rw [enter,sequence,validate_eq,Iteration.ProxyGuard.enter]
  apply continue_eq
  rintro ⟨result,t⟩
  exact follow_eq ok result t

theorem enter_iff (ok : Reads px ctx i read) :
    Ends (enter ctx i read ed need arg) h r t ↔
      Iteration.ProxyGuard.Entered px ctx ed need h arg i (r,t) := by
  rw [relation,Flow.Linear.runs_iff,enter_eq ok,Iteration.ProxyGuard.enter_iff]

theorem invalid (bad : ctx.callable h arg = false) :
    Ends (enter ctx i read ed .function arg) h .typeError t ↔
    ∃ exit u final, Ends (read returnKey) h exit u ∧ Ends (optional ctx.hooks i exit) u final t := by
  have rejected : Ends (validate ctx ed arg .function) h .typeError h :=
    IteratorGate.validate_iff.mpr (.invalid bad)
  constructor
  · intro ok
    obtain ⟨r,u,first,closing⟩ := AsyncMachine.bind.mp ok
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique rejected first
    change Ends (leave ctx i read .typeError) h .typeError t at closing
    obtain ⟨final,z,ran,done⟩ := AsyncMachine.bind.mp closing
    rw [relation,Flow.Runs.read_iff,Flow.Runs.done_iff] at done
    obtain ⟨_,rfl⟩ := done
    obtain ⟨exit,v,look,called⟩ := AsyncMachine.bind.mp ran
    exact ⟨exit,v,final,look,called⟩
  · rintro ⟨exit,u,final,read,called⟩
    exact AsyncMachine.bind.mpr ⟨.typeError,h,rejected,AsyncMachine.bind.mpr
      ⟨final,t,AsyncMachine.bind.mpr ⟨exit,u,read,called⟩,relation.mpr (.read .done)⟩⟩

end JsProof.JSCert.Registered.IteratorProxyGate
