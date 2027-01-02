import JModelIteratorAbruptNext
import JModelIteratorTrapRead
import JModelIteratorThrownSteps

/-!
Resolve get on the handler and validate its four identities. Only the compared property can allocate and throw the custom error.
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
open IteratorTrapVM (Selects Selection request request_eq)
open IteratorProxy (Models)
open IteratorProxyValue (trap)
open IteratorThrown (construct)

def pick (l : Layout) (i : ObjectId) : Selection :=
  .read fun h => if decide (i = l.handler) && decide (Proxies.Method.read = .read) &&
      decide (staticRead h i getKey = some (.object l.fn)) then
    .done (.normal (some l.fn))
  else .done .typeError

theorem selects (spec : Trap) (l : Layout) : Selects (proxy spec l) (pick l) := by
  intro i h
  change _ = some (IteratorProxyValue.lookup l h i .read)
  rw [pick,effect,IteratorProxyValue.lookup]
  split <;> rfl

def invoke (spec : Trap) (l : Layout) : IteratorProxy.Trap Cell :=
  fun fn handler target k receiver =>
    if decide (fn = l.fn) && decide (handler = l.handler) && decide (target = l.target) &&
        decide (receiver = .object l.result) then
      if k = .string spec.key then construct customId true
      else .done (.normal (.primitive spec.fallback))
    else emit IteratorTrace.stuck

theorem models (spec : Trap) (l : Layout) : Models (proxy spec l) (invoke spec l) := by
  intro f handler target k self h
  change _ = some (trap spec l h f handler target k self)
  rw [invoke,trap]
  split
  · split
    · exact IteratorThrown.raise_eq customId h
    · rfl
  · rfl

def read (i : ObjectId) (spec : Trap) (l : Layout) (j : ObjectId) (k : Key) :=
  request (proxy spec l) (pick l) (invoke spec l) (ops i spec).call j k (.object j)

theorem read_iff :
    Ends (read i spec l j k) h out t ↔
      Proxies.get (proxy spec l) (ops i spec).call h j k (.object j) = some (out,t) := by
  rw [relation,Flow.Linear.runs_iff,read,request_eq (selects spec l) (models spec l)]

theorem raised {e : V} (hit : Ends (invoke spec l fn handler target k self)
    h (.throwValue e) t) :
    fn = l.fn ∧ handler = l.handler ∧ target = l.target ∧ self = .object l.result ∧
      k = .string spec.key ∧ Ends (construct customId true) h (.throwValue e) t := by
  rw [relation,Flow.Linear.runs_iff,models spec l,Option.some.injEq] at hit
  obtain ⟨a,b,c,d,key,raised⟩ := IteratorProxyValue.thrown_key
    (p := spec) (l := l) (f := fn) (h := h) (handler := handler)
    (target := target) (k := k) (self := self) hit
  exact ⟨a,b,c,d,key,Flow.Linear.trace_iff.mpr
    ((IteratorThrown.raise_eq _ _).trans (congrArg some raised))⟩

end JsProof.JSCert.Registered.IteratorValueFailure
