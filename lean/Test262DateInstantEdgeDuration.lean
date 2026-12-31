import Test262DateInstantEdgeAllocation
import Test262TemporalTypesOrder

/-! Temporal.Duration.from on an ordinary literal with a single safe
integral field. A missing property is resolved through Object.prototype.
All ten reads share a heap because no getter is involved. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateInstantEdge
open Objects Objects.Temporal
open TemporalDurationString (Epoch Stored Make)
open DateInstant (Good Extends Store)
open GeneratorMeta (key V)
open Values (Number Text)
set_option exponentiation.threshold 4096
open TemporalTypes (Part durationKeys)

def nanos (n : Int) : V := .primitive (.number (.ofInt n))

def bag (n : Int) : Object := ({prototype:=some 7} : Object).put (key "nanoseconds")
  (.data (nanos n) true true true)

def observed (n : Int) : Part → V
  | .nanoseconds => nanos n
  | _ => .undef

inductive Fields (s : Store) (i : ObjectId) (n : Int) : List Part → Prop
  | done : Fields s i n []
  | next {p : Part} {ps : List Part} : (∀ call, Get call s.time.heap i (key p.name) (.object i) 2
       (.normal (observed n p),s.time.heap)) →
      Fields s i n ps → Fields s i n (p :: ps)

variable {s t : Store} {n : Int} {i : ObjectId}

theorem fields (live : Active s) (node : s.time.heap.node i = some (bag n)) :
    Fields s i n durationKeys := by
  have missing : ∀ k, (bag n).own k = none → ∀ call, Get call s.time.heap i k (.object i) 2
      (.normal .undef,s.time.heap) :=
    fun _ none _ => ⟨_,Search.parent node none rfl (.missing live.ordinary rfl rfl),.absent⟩
  unfold durationKeys
  exact .next (missing _ rfl) (.next (missing _ rfl) (.next (missing _ rfl)
    (.next (missing _ rfl) (.next (missing _ rfl) (.next (missing _ rfl)
      (.next (fun _ => ⟨_,Search.own node (Object.own_put _ _ _),.data⟩)
        (.next (missing _ rfl) (.next (missing _ rfl) (.next (missing _ rfl) .done)))))))))

structure FromBag (s : Store) (n : Int) (i : ObjectId) (t : Store) : Prop where
  duration : IntrinsicOwn.Reads s.time.heap 12 (key "Duration") (.object 20)
  method : IntrinsicOwn.Reads s.time.heap 20 (key "from") (.object 23)
  callable : family.calls 23 = true
  exactInteger : Dates.fromNumber (.ofInt n) = some (.finite n)
  allocated : ∃ j, ∃ m : Store, s.time.heap.node j = none ∧
    m = s.add (bag n) none none ∧ m.time.heap.node j = some (bag n) ∧
    Fields m j n durationKeys ∧ Created m (.duration (InstantShift.duration n)) i t

theorem fromBag (live : Active s) (safe : n.natAbs ≤ 2^53)
    (valid : (InstantShift.duration n).valid = true) :
    ∃ i t, FromBag s n i t ∧ Holds t i (.duration (InstantShift.duration n)) ∧
      Extends s t := by
  let m := s.add (bag n) none none
  have ext : Extends s m := DateInstant.extended _ _ _ _
  obtain ⟨j,t,made⟩ := allocate m (x:=.duration (InstantShift.duration n)) valid
  obtain ⟨fresh,node,_⟩ := s.time.push_state (bag n) none
  exact ⟨j,t,⟨fun _ => ⟨_,Search.own live.root rfl,.data⟩,
    fun _ => ⟨_,Search.own live.duration rfl,.data⟩,rfl,Dates.from_exact safe,
    ⟨_,m,fresh,rfl,node,fields (live.keep ext) node,made⟩⟩,made.holds,
    ext.trans made.preserves⟩

end JsProof.Test262.DateInstantEdge
