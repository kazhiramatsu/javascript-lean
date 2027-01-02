import JModelIteratorProxyOpen

/-!
The return path starts from the saved proxy. An invalid receiver exits before even resolving the proxy link. A valid receiver performs the lookup before the call and possible default allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorProxy
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Assignment.Closing (returnKey)
open Keyed.Constructor (nextKey)
open Iteration
variable {S : Type}

def finish (ops : Hooks S) (root i : ObjectId) (got : IteratorReturn.Result) :
    Code (Heap S) IteratorReturn.Result :=
  (IteratorReturn.optional ops i got).bind (IteratorWrapper.finish root)

theorem finish_eq (ops : Hooks S) (root i : ObjectId) (got : IteratorReturn.Result) (h : Heap S) :
    effect (finish ops root i got) h = some (Iteration.From.afterReturn ops root i (got,h)) := by
  rw [finish,sequence,IteratorReturn.optional_eq]
  exact IteratorWrapper.finish_eq _ _ _

def leave (px : Proxies.Hooks S) (read : Trap S) (ops : Hooks S) (root : ObjectId) :
    Option Record → Code (Heap S) IteratorReturn.Result
  | none => .done .typeError
  | some r => (proxyGet px read ops.call r.iterator returnKey (.object r.iterator)).bind
      (finish ops root r.iterator)

theorem unbranded (px : Proxies.Hooks S) (read : Trap S) (ops : Hooks S) (root : ObjectId)
    (h : Heap S) :
    Ends (leave px read ops root none) h .typeError h := relation.mpr .done

theorem leave_eq {px : Proxies.Hooks S} {read : Trap S} (ok : Models px read)
    (ops : Hooks S) (root : ObjectId) (slot : Option Record) (h : Heap S) :
    effect (leave px read ops root slot) h = Observed.leave px ops root h slot := by
  cases slot with
  | none => rfl
  | some r =>
    rw [leave,sequence,get_eq ok,Observed.leave]
    cases Proxies.get px ops.call h r.iterator returnKey (.object r.iterator) with
    | none => rfl
    | some pair => exact finish_eq _ _ _ pair.1 pair.2

theorem leave_iff {px : Proxies.Hooks S} {read : Trap S} {ops : Hooks S} {root : ObjectId}
    {r : Record} {h z : Heap S} {out : IteratorReturn.Result} (ok : Models px read) :
    Ends (leave px read ops root (some r)) h out z ↔
      ∃ got t, Ends (proxyGet px read ops.call r.iterator returnKey (.object r.iterator)) h got t ∧
        Iteration.From.afterReturn ops root r.iterator (got,t) = (out,z) := by
  rw [relation,Flow.Linear.runs_iff,leave_eq ok,Observed.leave_iff]
  constructor
  · rintro ⟨⟨got,t⟩,hit,finish'⟩
    refine ⟨got,t,?_,finish'⟩
    rw [relation,Flow.Linear.runs_iff,get_eq ok]
    exact hit
  · rintro ⟨got,t,hit,finish'⟩
    rw [relation,Flow.Linear.runs_iff,get_eq ok] at hit
    exact ⟨_,hit,finish'⟩

end JsProof.JSCert.Registered.IteratorProxy
