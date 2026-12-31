import ObjectTemporalInstantShift
import Test262DateInstantHeap

/-! A shared object graph for the Date constructor, Instant, Duration
and UTC ZonedDateTime. Extra slots never reuse existing identities. -/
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

def roots := (DateRealm.Example.box "Instant" 13).put (key "Duration")
  (.data (.object 20) true false true)

def inst := ((DateInstant.prototype.put (key "add") (.data (.object 17) true false true)).put
  (key "subtract") (.data (.object 18) true false true)).put
  (key "toZonedDateTimeISO") (.data (.object 19) true false true)

def durationClass := (({prototype:=some 3} : Object).put (key "prototype")
  (.data (.object 21) false false false)).put (key "from") (.data (.object 23) true false true)

def zone := DateRealm.Example.box "toString" 24

def methodObject : Object := {prototype:=some 3}

def types : Family → ObjectId
  | .duration => 21
  | .zonedDateTime => 22
  | _ => 14

def family : TemporalInvalid.Realm :=
  { DateInstant.target with prototype:=types, calls := fun i =>
    DateInstant.target.calls i || (17 ≤ i && i ≤ 20) || i == 23 || i == 24 }

def tail := [roots,DateInstant.owner,inst,methodObject,methodObject,methodObject,methodObject,
  methodObject,durationClass,{},zone,methodObject,methodObject]

def initial : Store := ⟨DateInstantRealm.world tail,fun _ => none⟩

structure Active (s : Store) : Prop where
  good : Good s
  root : s.time.heap.node 12 = some roots
  prototype : s.time.heap.node 14 = some inst
  duration : s.time.heap.node 20 = some durationClass
  zoned : s.time.heap.node 22 = some zone
  ordinary : s.time.heap.node 7 = some {}
  methods : ∀ i, (17 ≤ i ∧ i ≤ 19) ∨ i = 23 ∨ i = 24 →
    s.time.heap.node i = some methodObject

theorem active : Active initial := by
  refine ⟨⟨DateInstantRealm.ready _,⟨⟨⟨roots,rfl,rfl⟩,⟨DateInstant.owner,rfl,rfl⟩,
    ⟨inst,rfl,rfl⟩,rfl,⟨DateRealm.Example.box _ _,rfl,rfl⟩⟩,
    fun _ => ⟨16,rfl,inst,rfl,rfl⟩⟩⟩,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro i (⟨lo,hi⟩|rfl|rfl)
  · rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rfl
    rcases Nat.eq_or_lt_of_le (show i ≤ 18 from Nat.le_of_lt_succ lt) with rfl|lt
    · rfl
    cases Nat.le_antisymm (Nat.le_of_lt_succ lt) lo
    rfl
  · rfl
  · rfl

variable {s t : Store}

theorem Active.keep (h : Active s) (ext : Extends s t) : Active t :=
  ⟨h.good.keep ext,(ext.2.2 _ _ h.root).1,(ext.2.2 _ _ h.prototype).1,
    (ext.2.2 _ _ h.duration).1,(ext.2.2 _ _ h.zoned).1,(ext.2.2 _ _ h.ordinary).1,
    fun i hi => (ext.2.2 _ _ (h.methods i hi)).1⟩

end JsProof.Test262.DateInstantEdge
