import FlowTemporalStringPrecisionCall
import FlowTemporalPrecisionCall

/-!
Composition and exact frame for any subsequence. A query appends
only its argument. The existing receiver, slot, and all older nodes
survive each call.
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

def series (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId)
    (xs : List Query) : Code S Unit :=
  Flow.Series.compile (method strict r fn v i) xs

theorem series_iff :
    Flow.Runs sys (series strict r fn v i xs) w () t ↔ Runs strict r fn v i w xs t := by
  induction xs generalizing w with
  | nil =>
    rw [series,Flow.Series.empty]
    exact ⟨fun h => (by cases h; exact .nil),fun h => by cases h; rfl⟩
  | cons q xs ih =>
    rw [series,Flow.Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨_,called⟩ := method_iff.mp head
      exact .step called (ih.mp tail)
    · intro run
      cases run with
      | step h rest => exact ⟨_,method_iff.mpr ⟨_,h⟩,ih.mpr rest⟩

theorem append :
    TemporalWorld.Trace (series strict r fn v i (xs ++ ys)) w () t ↔
      ∃ mid, TemporalWorld.Trace (series strict r fn v i xs) w () mid ∧
        TemporalWorld.Trace (series strict r fn v i ys) mid () t :=
  Flow.Series.trace_append

def image (r : Realm) (fn : ObjectId) (w : World S) : List Query → World S
  | [] => w
  | q::xs => image r fn (w.push (q.bag.object r fn) none) xs

theorem frame (s : Saved r w v i) (steps : Runs strict r fn v i w xs t) :
    t = image r fn w xs ∧ t.symbol = w.symbol ∧
    t.heap.nodes.length = w.heap.nodes.length + xs.length ∧
    w.extendsHeap t ∧ Saved r t v i ∧ xs.all (Query.test v) = true := by
  induction steps with
  | nil => exact ⟨rfl,rfl,rfl,World.unchanged _,s,rfl⟩
  | @step w u t q qs j h _ ih =>
    obtain ⟨same,sym,size,more,kept,queries⟩ := ih h.receiver
    have arg := h.argument
    subst u
    refine ⟨same,sym,?_,World.append (World.push_state w (q.bag.object r fn) none).2.2.2 more,
      kept,?_⟩
    · rw [size,TemporalPrecisionComposition.push_count,List.length_cons,Nat.add_assoc,
        Nat.add_comm 1 qs.length]
    · rw [List.all_cons,Bool.and_eq_true]
      exact ⟨accepted_query h,queries⟩

end JsProof.Test262.TemporalStringPrecisionComposition
