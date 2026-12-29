import ObjectDateInstant
import Test262DateInstantRealm
import Test262TemporalDurationStringObserve

/-!
A single allocation order with separate Date and Temporal internal
slots. Both projections operate on the same ordinary object heap.
An Instant instance cannot alias the source Date or an earlier result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateInstant
open Objects Objects.Dates
open GeneratorMeta (key)
open DateInstantRealm (W realm world)

def site : TemporalInvalid.Site := ⟨.instant,.stringify⟩

def target : TemporalInvalid.Realm :=
  ⟨⟨12,7,8,13,fun _ => 14,15,fun i => realm.calls i || i == 13 || i == 15 || i == 16⟩,10,11⟩

def owner := ({prototype := some 3} : Object).put (key "prototype")
  (.data (.object 14) false false false)

def prototype := (DateRealm.Example.box "toString" 15).put
  (key "epochNanoseconds") (TemporalGetter.field 16)

def tail := [DateRealm.Example.box "Instant" 13,owner,prototype,
  ({prototype := some 3} : Object),{prototype := some 3}]

structure Store where
  dates : W
  slots : ObjectId → Option Temporal.Payload

def Store.time (s : Store) : Temporal.World Nat := ⟨s.dates.heap,s.slots,0⟩

def Store.add (s : Store) (o : Object) (d : Option Epoch) (x : Option Temporal.Payload) : Store :=
  ⟨s.dates.push o d,(s.time.push o x).internal⟩

def initial : Store := ⟨world tail,fun _ => none⟩

structure Good (s : Store) : Prop where
  dates : DateInstantRealm.Ready s.dates
  clock : TemporalDurationString.Ambient target site s.time

theorem initial_good : Good initial := by
  refine ⟨DateInstantRealm.ready _,⟨⟨⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩,
    ⟨owner,rfl,Object.own_put _ _ _⟩,⟨prototype,rfl,?_⟩,rfl,
    ⟨DateRealm.Example.box _ _,rfl,Object.own_put _ _ _⟩⟩,?_⟩⟩
  · unfold prototype
    rw [Object.own_put_other _ (by decide : key site.op.name ≠ key "epochNanoseconds")]
    exact Object.own_put _ _ _
  · intro _
    exact ⟨16,rfl,prototype,rfl,Object.own_put _ _ _⟩

def Extends (s t : Store) := s.dates.extendsHeap t.dates ∧ s.time.extendsHeap t.time

variable {s t u : Store}

theorem extended (s : Store) (o : Object) (d : Option Epoch) (x : Option Temporal.Payload) :
    Extends s (s.add o d x) :=
  ⟨(s.dates.pushed o d).2.2.2,s.time.push_preserves o x⟩

theorem Extends.trans (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨World.append a.1 b.1,Temporal.World.append a.2 b.2⟩

theorem Good.keep (h : Good s) (a : Extends s t) : Good t :=
  ⟨h.dates.keep a.1,h.clock.keep a.2⟩

theorem fresh (h : Good s) {e : Epoch} (ok : e.Valid) :
    ∃ i t, DateRealm.Created realm s.dates e i t.dates ∧
      t.time.internal i = none ∧ Extends s t := by
  let o := DateRealm.plain realm
  obtain ⟨unused,node,slot,pres⟩ := s.dates.pushed o (some e)
  refine ⟨_,s.add o (some e) none,
    ⟨h.dates.base.instantiable,h.dates.capture.1,unused,rfl,⟨node,slot,ok⟩,pres⟩,
    (s.time.push_state o none).2.2.1,extended _ _ _ _⟩

def converted (n : Int) (w : W) : Step Nat ObjectId :=
  if Temporal.validInstant n then
    some (.normal w.heap.nodes.length,w.push {prototype := some (target.prototype .instant)} none)
  else none

def range (w : W) : Step Nat ObjectId :=
  some (.throwValue (.object w.heap.nodes.length),w.push (TemporalInvalid.rangeObject target) none)

abbrev operation : Body Nat ObjectId := Instant.body range converted

structure Returned (s : Store) (i : ObjectId) (n : Int) (j : ObjectId) (t : Store) : Prop where
  call : DateInstantRealm.Bound s.dates i
  entered : enter s.dates (.object i) [] operation = some (.normal j,t.dates)
  made : TemporalDurationString.Make target s.time (.instant n) j t.time
  distinct : i ≠ j
  clear : t.dates.internal j = none
  read : TemporalDurationString.Epoch t.time .instant j n

theorem returned (h : Good s) {i n} (date : DateRealm.Holds realm s.dates i (.finite n)) :
    ∃ j t, Returned s i (Instant.ns n) j t ∧ Extends s t := by
  let ns := Instant.ns n
  let obj : Object := {prototype := some (target.prototype .instant)}
  let t := s.add obj none (some (.instant ns))
  have valid := Instant.fits date.valid
  have ext : Extends s t := extended _ _ _ _
  obtain ⟨j,z,made,_saved,_pres⟩ := TemporalDurationString.allocate target s.time valid
  have eq := made.result
  rw [Temporal.World.create,valid,ite_eq_left rfl] at eq
  cases eq
  have eqns := TemporalDurationString.read_epoch (h.keep ext).clock
    (TemporalDurationString.stored made.created) rfl (n := ns) rfl
  refine ⟨_,t,⟨h.dates.bound date,?_,made,Nat.ne_of_lt (Heap.node_lt date.node),
    (s.dates.pushed obj none).2.2.1,eqns⟩,ext⟩
  rw [operation,Instant.branded date.slot date.valid,converted]
  change Temporal.validInstant (Instant.ns n) = true at valid
  rw [valid]; rfl

theorem rejected (h : Good s) {i} (date : DateRealm.Holds realm s.dates i .invalid) :
    ∃ t, DateInstantRealm.Bound s.dates i ∧
      enter s.dates (.object i) [] operation =
        some (.throwValue (.object s.dates.heap.nodes.length),t.dates) ∧
      TemporalInvalid.Caught target s.time t.time ∧ Extends s t := by
  let obj := TemporalInvalid.rangeObject target
  let t := s.add obj none none
  have ext : Extends s t := extended _ _ _ _
  obtain ⟨unused,node,slot,_⟩ := s.time.push_state obj none
  obtain ⟨_,base,own⟩ := (h.keep ext).clock.live.error
  refine ⟨t,h.dates.bound date,Instant.invalid date.slot range converted,
    ⟨_,rfl,unused,node,slot,?_⟩,ext⟩
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),.data⟩

end JsProof.Test262.DateInstant
