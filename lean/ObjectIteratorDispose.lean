import ObjectAssignmentClose

/-!
Iterator.prototype [ %Symbol.dispose% ] from the draft ECMA-262
section with that title, after the 2025 edition. Shared GetMethod
and Call agree with the first part of IteratorClose on object
receivers. The draft operation discards the normal return value,
so it does not require an object result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Dispose
open Assignment.Closing (Hooks returnKey invoke)

variable {S : Type} {ops : Hooks S} {h t z : Heap S} {i fn : ObjectId}
  {v err : Value} {out : Outcome S Value}

def finish (ops : Hooks S) (i : ObjectId) (read : Outcome S Value) :=
  Outcome.map (fun _ => Value.undef) (invoke ops i read)

def run (ops : Hooks S) (h : Heap S) (i : ObjectId) : Option (Outcome S Value) :=
  (get ops.call h i returnKey (.object i) h.nodes.length).map (finish ops i)

def Disposed (ops : Hooks S) (h : Heap S) (i : ObjectId) (out : Outcome S Value) :=
  ∃ read, Get ops.call h i returnKey (.object i) h.nodes.length read ∧ finish ops i read = out

theorem run_iff : run ops h i = some out ↔ Disposed ops h i out := by
  constructor
  · intro ok
    unfold run at ok
    cases got : get ops.call h i returnKey (.object i) h.nodes.length with
    | none => rw [got] at ok; cases ok
    | some read =>
      rw [got] at ok
      exact ⟨read,get_iff.mpr got,Option.some.inj ok⟩
  · rintro ⟨read,got,rfl⟩
    rw [run,get_iff.mp got];rfl

theorem no_method (missing : Get ops.call h i returnKey (.object i) h.nodes.length (.normal .undef,t)) :
    run ops h i = some (.normal .undef,t) :=
  run_iff.mpr ⟨_,missing,rfl⟩

theorem discarded (got : Get ops.call h i returnKey (.object i) h.nodes.length
    (.normal (.object fn),t)) (callable : ops.callable t fn = true)
    (body : ops.call fn (.object i) [] t = (.normal v,z)) :
    run ops h i = some (.normal .undef,z) := by
  refine run_iff.mpr ⟨_,got,?_⟩
  rw [finish,invoke,ite_eq_left callable,body]
  rfl

theorem body_failure (got : Get ops.call h i returnKey (.object i) h.nodes.length
    (.normal (.object fn),t)) (callable : ops.callable t fn = true)
    (body : ops.call fn (.object i) [] t = (.throwValue err,z)) :
    run ops h i = some (.throwValue err,z) := by
  refine run_iff.mpr ⟨_,got,?_⟩
  rw [finish,invoke,ite_eq_left callable,body]
  rfl

theorem getter_failure (got : Get ops.call h i returnKey (.object i) h.nodes.length
    (.throwValue err,t)) :
    run ops h i = some (.throwValue err,t) :=
  run_iff.mpr ⟨_,got,rfl⟩

theorem not_callable (got : Get ops.call h i returnKey (.object i) h.nodes.length
    (.normal (.object fn),t)) (invalid : ops.callable t fn = false) :
    run ops h i = some (.typeError,t) := by
  refine run_iff.mpr ⟨_,got,?_⟩
  rw [finish,invoke,invalid]
  rfl

end Dispose

end JsProof.Objects.Iteration
