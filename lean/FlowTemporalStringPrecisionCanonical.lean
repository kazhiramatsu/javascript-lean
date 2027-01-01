import FlowTemporalStringPrecisionRun

/-!
Construct the VM run from a program check, the initial realm and its
prototype hypotheses. The result state is the push of a receiver and
exactly one argument per row. Only the individual read, conversion and
allocation laws are needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

open TemporalInvalidComposition (member_step)
open TemporalWorld (allocate_iff)

theorem step (strict : Bool) (live : Live r (site v.family) w) (clean : Pristine r fn w)
    (s : Saved r w v i) (ok : q.test v = true) :
    Flow.Runs sys (method strict r fn v i q) w () (w.push (q.bag.object r fn) none) := by
  obtain ⟨given,passed⟩ := Bool.and_eq_true_iff.mp ok
  rw [method,member_step,test_step,test_step,Flow.Runs.bind_iff]
  refine ⟨s.ready.method live rfl,live.callable,given,_,_,allocate_iff.mpr ⟨rfl,rfl⟩,
    seq_iff.mpr ⟨_,?_,constant_ok _ _ _ _⟩⟩
  obtain ⟨_,node,_,ext⟩ := World.push_state w (q.bag.object r fn) none
  have next := s.keep ext
  rw [invoke,saved_step,TemporalInvalidComposition.gate_step,Flow.Runs.bind_iff]
  refine ⟨next,(fun _ k => accepted next.ready.branded _ _ k),?_⟩
  cases found : settings v.family q.bag with
  | none => rw [found] at passed; cases passed
  | some cfg =>
    rw [found] at passed
    have seen := TemporalPrecision.visible (clean.more ext) (b := q.bag) node
    exact ⟨_,_,select_iff.mpr ⟨resolved seen found,rfl⟩,ensure_iff.mpr ⟨passed,rfl⟩⟩

theorem constructed_series (strict : Bool) (live : Live r (site v.family) w)
    (clean : Pristine r fn w) (s : Saved r w v i)
    (ok : xs.all (Query.test v) = true) :
    Flow.Runs sys (series strict r fn v i xs) w () (image r fn w xs) := by
  induction xs generalizing w with
  | nil => exact .done
  | cons q xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ext := (World.push_state w (q.bag.object r fn) none).2.2.2
    rw [series,Flow.Series.cons]
    exact ⟨_,step strict live clean s first,ih (live.preserved ext) (clean.more ext)
      (s.keep ext) tail⟩

def initial (r : Realm) (w : World S) (v : Payload) : World S :=
  w.push {prototype := some (r.prototype v.family)} (some v)

theorem canonical (strict : Bool) (live : Live r (site p.input.family) w)
    (clean : Pristine r fn w) (source : p.input.Valid v)
    (ok : p.steps.all (Query.test v) = true) :
    TemporalWorld.Trace (compile strict r fn p) w (v,w.heap.nodes.length,initial r w v)
      (image r fn (initial r w v) p.steps) := by
  have actual : w.create r.prototype v = some (w.heap.nodes.length,initial r w v) := by
    rw [World.create,ite_eq_left source.2.2.2]; rfl
  obtain ⟨i,u,eq,fresh⟩ := World.created w r.prototype source.2.2.2
  cases Option.some.inj (eq.symm.trans actual)
  have ext := fresh.2.2.2.2.2.2
  have here := live.preserved ext
  rw [← source.2.2.1] at here
  rw [TemporalWorld.trace_iff,compile,Flow.Runs.bind_iff]
  exact ⟨(v,w.heap.nodes.length),_,begin_iff.mpr ⟨source,TemporalBuiltin.resolved strict
    (.ctor live.first),actual,fresh,TemporalBuiltin.bound _ _ _⟩,
    Flow.Runs.read_iff.mpr (seq_iff.mpr ⟨_,constructed_series strict here (clean.more ext)
      (retained fresh) ok,.done⟩)⟩

theorem projection (run : Executed strict r fn w p v i u t) :
    TemporalAccessorComposition.construct p.input = some v ∧ i = w.heap.nodes.length ∧
    u = initial r w v ∧ t = image r fn (initial r w v) p.steps ∧
    t.heap.nodes.length = w.heap.nodes.length + 1 + p.steps.length ∧
    t.symbol = w.symbol ∧ p.steps.all (Query.test v) = true := by
  have eq := run.created
  rw [World.create,ite_eq_left run.source.2.2.2] at eq
  cases eq
  obtain ⟨img,sym,len,_,_,ok⟩ := frame (retained run.fresh) run.sequence
  rw [TemporalPrecisionComposition.push_count] at len
  exact ⟨TemporalAccessorComposition.construct_iff.mpr run.source,rfl,rfl,img,len,sym,ok⟩

end JsProof.Test262.TemporalStringPrecisionComposition
