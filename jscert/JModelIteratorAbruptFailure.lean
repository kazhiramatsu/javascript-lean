import JModelIteratorAbruptTrap

/-!
The failure path includes a successful next, a falsy done and a throwing value. Every possible eager consumer stops with that same exception and heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorValueFailure
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorProxyValue (Trap Layout layout getKey errorId customId home ops proxy)
open IteratorInputs (userNext callback)
open IteratorClosure (on realm)
open IteratorShape (ordinaryFunction)
open Keyed.Constructor (doneKey valueKey)
open Iteration (Record)
open IteratorClassFields (Plain)
variable {p : IteratorProxyValue.Program} {spec : Trap} {l : Layout}
  {r : Record} {err : ObjectId} {out : Objects.Completion V}
open Iteration.ProxyResult (transfer Failed protocol)
open IteratorProxyValue (examine)

def Failure (i : ObjectId) (spec : Trap) (r : Record) (h : Memory) (e : V) (t : Memory) :=
  ∃ j after v before, Ends (advance i spec r) h j after ∧
    Ends (read i spec (layout h) j doneKey) after (.normal v) before ∧
    Properties.truthy v = false ∧
    Ends (read i spec (layout h) j valueKey) before (.throwValue e) t

theorem failure_iff :
    Failure i spec r h v t ↔ Failed (ops i spec) (proxy spec (layout h)) r h v t :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr advance_iff (and_congr read_iff (and_congr Iff.rfl read_iff))

theorem stops (hit : Failure i spec r h v t) (c : Iteration.Eager.Cursor) :
    transfer (ops i spec) (proxy spec (layout h)) r h c =
      some (.stop (.throwValue v),t) :=
  Iteration.ProxyResult.propagates (failure_iff.mp hit) c

theorem checked :
    Failure i p.spec r h (.object err) t ↔ examine p h i r = some (err,t) := by
  refine ⟨?_,fun hit => failure_iff.mpr (IteratorProxyValue.examined hit).1⟩
  intro hit
  dsimp only [examine]
  rw [Iteration.ProxyResult.failed_iff.mpr (failure_iff.mp hit)]

theorem returned (hit : Ends (advance i spec r) h j t) :
    r.iterator = i ∧ r.method = .object userNext ∧ Ends (result spec.done) h j t := by
  rw [advance,AsyncMachine.checked,decide_eq_true_iff] at hit
  obtain ⟨same,hit⟩ := hit
  cases m : r.method with
  | object fn =>
    rw [m,next,AsyncMachine.checked,decide_eq_true_iff] at hit
    cases hit.1
    exact ⟨same,rfl,hit.2⟩
  | _ => rw [m] at hit; cases relation.mp hit

end JsProof.JSCert.Registered.IteratorValueFailure
