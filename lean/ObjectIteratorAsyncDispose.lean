import ObjectIteratorDispose

/-!
ECMA-262 after the 2025 edition, §27.1.4.1. This is the synchronous
part between capability allocation and wrapping the method result.
GetMethod and Call use one receiver. Preserve a thrown reason and
all heap changes. Distinguish no method from a method returning
undefined, because the latter must still be wrapped and observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.AsyncDispose
open Assignment.Closing (Hooks returnKey invoke)

variable {S : Type} {hooks : Hooks S} {h t u : Heap S} {i fn : ObjectId}
  {v err : Value} {out : Outcome S (Option Value)}

def request (ops : Hooks S) (heap : Heap S) (owner : ObjectId) :=
  (get ops.call heap owner returnKey (.object owner) heap.nodes.length).map (invoke ops owner)

def Requested (ops : Hooks S) (heap : Heap S) (owner : ObjectId)
    (answer : Outcome S (Option Value)) : Prop :=
  ∃ read, Get ops.call heap owner returnKey (.object owner) heap.nodes.length read ∧
    invoke ops owner read = answer

theorem request_iff : request hooks h i = some out ↔ Requested hooks h i out := by
  constructor
  · intro ok
    rw [request] at ok
    cases got : get hooks.call h i returnKey (.object i) h.nodes.length with
    | none => rw [got] at ok;cases ok
    | some value => rw [got] at ok;exact ⟨_,get_iff.mpr got,Option.some.inj ok⟩
  · rintro ⟨_,got,rfl⟩
    rw [request,get_iff.mp got];rfl

theorem Requested.synchronous (ran : Requested hooks h i out) :
    Dispose.Disposed hooks h i (Outcome.map (fun _ => Value.undef) out) := by
  obtain ⟨_,found,rfl⟩ := ran
  exact ⟨_,found,rfl⟩

theorem absent (read : Get hooks.call h i returnKey (.object i) h.nodes.length
    (.normal .undef,t)) : Requested hooks h i (.normal none,t) := ⟨_,read,rfl⟩

theorem getter_abrupt (read : Get hooks.call h i returnKey (.object i) h.nodes.length
    (.throwValue err,t)) : Requested hooks h i (.throwValue err,t) := ⟨_,read,rfl⟩

theorem called (read : Get hooks.call h i returnKey (.object i) h.nodes.length
    (.normal (.object fn),t)) (callable : hooks.callable t fn = true)
    (body : hooks.call fn (.object i) [] t = (.normal v,u)) :
    Requested hooks h i (.normal (some v),u) := by
  refine ⟨_,read,?_⟩
  rw [invoke,ite_eq_left callable,body]
  rfl

theorem call_abrupt (read : Get hooks.call h i returnKey (.object i) h.nodes.length
    (.normal (.object fn),t)) (callable : hooks.callable t fn = true)
    (body : hooks.call fn (.object i) [] t = (.throwValue err,u)) :
    Requested hooks h i (.throwValue err,u) := by
  refine ⟨_,read,?_⟩
  rw [invoke,ite_eq_left callable,body]
  rfl

theorem Requested.unique (ran : Requested hooks h i out) (other : Requested hooks h i answer) :
    out = answer := Option.some.inj ((request_iff.mpr ran).symm.trans (request_iff.mpr other))


end JsProof.Objects.Iteration.AsyncDispose
