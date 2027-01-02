import JModelIteratorObservedPair

/-!
Assign through ordinary Set, including prototype lookup and any accessor effects. A false return and an abrupt completion both block the live-method write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorObserved
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorFrom (ObjectResult)
open Keyed.Constructor (doneKey valueKey)
open IteratorApply (Read read_iff)
open IteratorClosure (on)
variable {v : V} {name : Key} {expected : ObjectResult} {call : Calls Cell}
  {out : Response} {fixed : Bool}
def put (i : ObjectId) (name : Key) (v : V) : Code Memory Unit :=
  (IteratorProperty.assign IteratorTrace.call i name v).bind fun
    | .normal true => .done ()
    | _ => .blocked "iterator field was not writable"

theorem put_iff :
    Ends (put i name v) h () t ↔
      Objects.Set IteratorTrace.call h i name v (.object i) h.nodes.length (.normal true,t) := by
  rw [put,AsyncMachine.bind]
  constructor
  · rintro ⟨exit,u,ran,done⟩
    cases exit with
    | normal b =>
      cases b with
      | false => cases relation.mp done
      | true =>
        cases (Flow.Runs.done_iff.mp (relation.mp done)).2
        exact IteratorProperty.assigned.mp ran
    | _ => cases relation.mp done
  · exact fun got => ⟨.normal true,t,IteratorProperty.assigned.mpr got,relation.mpr .done⟩

theorem written :
    Ends (put i name v) h () t ↔ IteratorLive.write h i name v = some t := by
  rw [put_iff]
  refine ⟨?_,IteratorLive.written⟩
  intro hit
  rw [IteratorLive.write,Objects.set_iff.mp hit]
  rfl

theorem put_eq (i : ObjectId) (name : Key) (v : V) (h : Memory) :
    store (put i name v) h = IteratorLive.write h i name v := by
  rw [put,store_bind,IteratorProperty.assign_eq,IteratorLive.write]
  apply continue_eq
  rintro ⟨tag,t⟩
  cases tag with
  | normal b => cases b <;> rfl
  | _ => rfl

end JsProof.JSCert.Registered.IteratorObserved
