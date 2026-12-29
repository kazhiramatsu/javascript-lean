import Test262TemporalWideRealm

/-!
Read the microseconds accessor with the actual receiver. ToDuration
observes the single-property literal in the prescribed field order.
Comparison sees the two newly stored, distinct Duration objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWide
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Source Built Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open TemporalUnitOrder (Actors Both Install left right)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Wide (Expected)
open IntrinsicOwn (HasSlot)

variable {S : Type} {r : Realm} {s : Site} {w u v z : World S} {fn i j : ObjectId}
  {d : Duration} {e : Expected} {strict : Bool}

def getter (w : World S) (id : ObjectId) (_ : List V) (h : Heap S) :
    Option (Outcome S V) := do
  let .duration stored ← w.internal id | none
  return (.normal (.primitive (.number (.ofInt stored.microseconds))),h)

structure Getter (w : World S) (i : ObjectId) (value : Number) : Prop where
  listed : TemporalGetter.registered "microseconds" (TemporalAPI.getters "Duration") = true
  access : ∃ g, ∀ call : Calls S, call g (.object i) [] w.heap =
    (.normal (.primitive (.number value)),w.heap) →
    Get call w.heap i (key "microseconds") (.object i) 2 (.normal (.primitive (.number value)),w.heap)
  read : enter w.slots (.require .duration) (.object i) [] w.heap (getter w) =
    some (.normal (.primitive (.number value)),w.heap)

theorem read (ambient : Runtime r w) (held : Held r w ⟨.duration d,0⟩ i) :
    Getter w i (.ofInt d.microseconds) := by
  obtain ⟨_,g,_,_,_,_,⟨_,node,slot⟩,_⟩ := ambient.table
  obtain ⟨_,_,_,_,obj⟩ := held.ready
  refine ⟨by decide,⟨g,?_⟩,?_⟩
  · intro call eq
    refine ⟨_,Search.parent obj rfl rfl (.own node slot),?_⟩
    rw [← eq]
    exact Objects.Read.getter
  · have brand : w.slots i .duration = true := held.ready.branded
    rw [accepted brand,getter,held.slot]
    rfl

def inc : TemporalTypes.Bag := [(.microseconds,.int 1)]

structure Follow (strict : Bool) (r : Realm) (w : World S) (i : ObjectId) (d : Duration)
    (e : Expected) (z : World S) : Prop where
  used : Wide.Observed d e
  micros : Getter w i e.micros
  printed : ∃ m : Realm, Live m ⟨.duration,.stringify⟩ w ∧
    TemporalInvalid.MemberLookup m ⟨.duration,.stringify⟩ w i ∧
    TemporalInvalid.Enters ⟨.duration,.stringify⟩ w i [] ∧
    w.internal i = some (.duration d) ∧ Render.durationText .auto (Wide.seconds d) = e.shown
  compared : ∃ m f, Live m ⟨.duration,.compare⟩ w ∧
    TemporalBuiltin.Resolved strict w.heap r.root m.fn (Site.target ⟨.duration,.compare⟩) ∧
    Live f ⟨.duration,.add⟩ w ∧ TemporalInvalid.MemberLookup f ⟨.duration,.add⟩ w i ∧
    ∃ arg u v j, TemporalTypes.Made r w inc arg u ∧
      TemporalInvalid.Enters ⟨.duration,.add⟩ u i [.object arg] ∧
      TemporalTypes.ToDuration r u inc arg false v ∧ TemporalTypes.duration inc = Wide.tick ∧
      Created r v ⟨.duration d,0⟩ j z ∧ i ≠ j ∧
      Held r z ⟨.duration d,0⟩ j ∧ Held r z ⟨.duration d,0⟩ i ∧
      Wide.compareTime d d = e.compared

theorem follow (strict : Bool) (ambient : Runtime r w) (held : Held r w ⟨.duration d,0⟩ i)
    (post : Wide.Observed d e) : ∃ z, Follow strict r w i d e z ∧ w.extendsHeap z := by
  obtain ⟨c,g,f,a,k,_,_,fmt,add,cmp⟩ := ambient.table
  have get := read ambient held
  rw [post.getter] at get
  have print : TemporalInvalid.Ready (api r c f) w .duration i := held.ready
  have plus : TemporalInvalid.Ready (api r c a) w .duration i := held.ready
  obtain ⟨arg,u,made,stored,wu⟩ := TemporalTypes.made r w inc
  obtain ⟨v,converted,uv⟩ := TemporalTypes.toDuration stored (ambient.clean.preserved wu)
    (sub := false) (by decide)
  have wv := World.append wu uv
  obtain ⟨raw,_,_,saved⟩ := post.added
  obtain ⟨j,z,fresh,new,vz⟩ := TemporalRound.create r v (p := ⟨.duration d,0⟩) saved.output
  have different : i ≠ j := by
    obtain ⟨_,_,_,_,node⟩ := (held.more wv).ready
    intro eq
    subst i
    rw [fresh.2.2.1] at node
    cases node
  have wz := World.append wv vz
  exact ⟨_,⟨post,get,⟨_,fmt,print.method fmt rfl,
    TemporalInvalid.enters held.ready [],held.slot,post.render⟩,
    ⟨_,_,cmp,cmp.resolved strict,add,plus.method add rfl,_,_,_,_,made,
     TemporalInvalid.enters (held.more wu).ready _,converted,rfl,
     fresh,different,new,held.more wz,post.compare⟩⟩,wz⟩

end JsProof.Test262.TemporalWide
