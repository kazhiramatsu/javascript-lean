import Test262TemporalCalendarObjectSetup

/-!
The callback installs a real accessor on an existing entry. Reading the
internal slot after the mutation leaves the log empty, so compareArray
stops after the two zero length reads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarObject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}
open TemporalPartialAccess (EligibleList Eligible Outside Configured Dense values)
open TemporalCalendarChange (Live Copy Resolved)
open TemporalPartial (Constructed)
open TemporalDay (bound Initialized Pending)
open TopLevel (Env)
variable {ids : List ObjectId} {k n : Nat}

variable {src : Source}

def EqualArrays (t : World S) (a b : ObjectId) :=
  ∃ length : Nat,
    IntrinsicOwn.Reads t.heap b Assign.lengthKey (.primitive (.number (.ofNat length))) ∧
    IntrinsicOwn.Reads t.heap a Assign.lengthKey (.primitive (.number (.ofNat length))) ∧
    ∀ k < length, ∃ y, IntrinsicOwn.Reads t.heap b (Assign.indexKey k) y ∧
      IntrinsicOwn.Reads t.heap a (Assign.indexKey k) y

structure Iteration (strict : Bool) (r : Realm) (f : Family) (src : Source)
    (w : World S) (j : ObjectId) (t : World S) : Prop where
  run : ∃ actual expected u v g z receiver m out,
    TemporalTypes.Literal r w [] actual u ∧ TemporalTypes.Literal r u [] expected v ∧
    Configured [key "calendar"] r v g j z ∧
    TemporalPartialAccess.WouldRead z j (key "calendar") ∧
    Constructed strict r z f src receiver m ∧
    Copy strict r f m receiver [.object j] out t ∧
    EqualArrays t actual expected

theorem iteration (strict : Bool) (h : Live r e f base) (ok : receives f = true)
    (valid : TemporalPartial.usable f src = true)
    (bw : base.extendsHeap w) (items : Inputs r base w (j::ids)) :
    ∃ t, Iteration strict r f src w j t ∧ Outside w j t ∧ base.extendsHeap t := by
  obtain ⟨fresh,known⟩ := items.1.2 j (.head _)
  obtain ⟨a,u,actual,wu,left⟩ := blank r w known
  obtain ⟨b,v,expected,uv,right⟩ := blank r u ((items.more wu).1.2 j (.head _)).2
  have wv := World.append wu uv
  obtain ⟨g,_,ready⟩ := ((items.more wv).1.2 j (.head _)).2
  obtain ⟨z,added⟩ := TemporalPartialAccess.configure ready (ks := [key "calendar"]) (by decide)
  have wz := after wv added.frame
  have bz := wz.before fresh bw
  obtain ⟨i,m,made,zm⟩ := TemporalPartial.construct strict (h.host.more bz) valid
  have id : TemporalSlot.lookup m j = some ISO.isoId := by
    obtain ⟨_,_,_,_,_,_,node⟩ := known
    obtain ⟨o,changed,_⟩ := added.object
    unfold TemporalSlot.lookup
    rw [(zm.2 _ _ changed).2,wz.slots _ _ node]
    exact items.2 j (.head _)
  obtain ⟨out,t,copied⟩ := TemporalCalendarChange.copy strict (h.more (World.append bz zm))
    made.ready ok (args := [.object j]) (fun parser _ => CalendarChange.readsSlot id parser)
  have zt := World.append zm copied.frame
  have equal : EqualArrays t a b :=
    ⟨0,right _ added.frame _ zt,left _ (after uv added.frame) _ zt,
      fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  have wt : Outside w j t := by
    refine ⟨zt.1.trans wz.extra,?_,?_⟩
    · intro k n seen ne
      exact (zt.2 _ _ (wz.node _ _ seen ne)).1
    intro k n seen
    have present : ∃ o, z.heap.node k = some o := by
      by_cases eq : k = j
      · subst k
        obtain ⟨o,someNode,_⟩ := added.object
        exact ⟨o,someNode⟩
      exact ⟨_,wz.node _ _ seen eq⟩
    obtain ⟨o,node⟩ := present
    exact (zt.2 _ _ node).2.trans (wz.slots _ _ seen)
  exact ⟨_,⟨a,b,u,v,g,z,i,m,out,actual,expected,added,added.getter _ (.head _),
    made,copied,equal⟩,wt,World.append bz zt⟩

end JsProof.Test262.TemporalCalendarObject
