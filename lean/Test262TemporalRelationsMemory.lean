import Test262TemporalRelationsRealm

/-!
Extend an existing heap and its zone table together. Conversion
copies cannot alias any live operand, even when both have equal
internal slots or both names refer to the same object.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelations
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalInvalid (Realm Site Live Ready)
open ISO.Bounds (Stamp zoneNS)
open ZoneString (Zone)
open Relations (fields order zone same)
open TemporalStringSeries (Memory Ext)
open TopLevel (Goal Cell Env)
variable {S : Type} {r : Realm} {s : Signature} {f : Family} {i j k : ObjectId}
  {strict writable : Bool} {m n l u v : Memory S} {a b : Stamp} {x : String}
  {e h : Env} {ds : List Definition} {src : Source} {w t : World S} {q : Query}

open TemporalZone (store)
open TemporalRound (Held Created)

def point (a : Stamp) : TemporalRound.Point := ⟨a.payload,zoneNS a.zone⟩

structure Stored (r : Realm) (f : Family) (m : Memory S) (a : Stamp) (i : ObjectId) : Prop where
  held : Held r m.state (point a) i
  value : Suitable f a
  saved : m.zones i = zone a

theorem Stored.ready (obj : Stored r f m a i) : Ready r m.state f i := by
  rw [← obj.value.brand]
  exact obj.held.ready

theorem Stored.more (obj : Stored r f m a i) (ext : Ext m n) : Stored r f n a i := by
  obtain ⟨_,_,_,_,node⟩ := obj.ready
  exact ⟨obj.held.more ext.heap,obj.value,(ext.frame _ _ node).trans obj.saved⟩

structure Allocated (r : Realm) (f : Family) (m : Memory S) (a : Stamp)
    (i : ObjectId) (n : Memory S) : Prop where
  made : Created r m.state (point a) i n.state
  update : n.zones = store m.zones i a
  slots : Stored r f n a i

theorem allocate (r : Realm) (m : Memory S) (good : Suitable f a) :
    ∃ i n, Allocated r f m a i n ∧ Ext m n := by
  obtain ⟨i,t,made,held,mt⟩ := TemporalRound.create r m.state (p := point a) good.valid
  have saved : store m.zones i a i = zone a := by
    rw [store,ite_eq_left rfl]; rfl
  refine ⟨i,⟨t,store m.zones i a⟩,⟨made,rfl,held,good,saved⟩,mt,?_⟩
  intro j o old
  apply TemporalZone.frame
  intro eq
  rw [← eq,made.2.2.1] at old
  cases old

theorem Allocated.distinct {b : Stamp} (fresh : Allocated r f m a i n)
    (old : Stored r f m b j) : i ≠ j := by
  intro eq
  obtain ⟨_,_,_,_,node⟩ := old.ready
  rw [← eq,fresh.made.2.2.1] at node
  cases node

structure CreatedFrom (strict : Bool) (r : Realm) (f : Family) (src : Source)
    (m : Memory S) (a : Stamp) (i : ObjectId) (n : Memory S) : Prop where
  lookup : Invoked strict r f m.state src
  arguments : Origin f src a
  allocated : Allocated r f m a i n

theorem create (strict : Bool) (live : Home r s m.state) (ok : src.read s.family = some a) :
    ∃ i n, CreatedFrom strict r s.family src m a i n ∧ Ext m n := by
  obtain ⟨read,good⟩ := origin ok
  obtain ⟨i,n,out,ext⟩ := allocate r m good
  exact ⟨i,n,⟨invoked strict live _,read,out⟩,ext⟩

end JsProof.Test262.TemporalRelations
