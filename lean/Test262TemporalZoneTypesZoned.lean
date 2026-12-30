import Test262TemporalZoneTypesBound
import Test262TemporalZoneTypesFields

/-!
Both comparison orders go through ToTemporalZonedDateTime. Only a
bad second argument is preceded by copying the first argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def Encoded (r : Realm) (w : World S) (xs : TemporalTypes.Bag) (field : Part)
    (value : V) (i : ObjectId) (t : World S) :=
  i = w.heap.nodes.length ∧ t = w.push (extra r xs field value) none

theorem encoded (r : Realm) (w : World S) (xs : TemporalTypes.Bag) (field : Part) (v : V) :
    ∃ i t, Encoded r w xs field v i t ∧ Plain r xs field v t i ∧ w.extendsHeap t := by
  obtain ⟨_,node,slot,ext⟩ := World.push_state w (extra r xs field v) none
  exact ⟨_,_,⟨rfl,rfl⟩,⟨node,slot⟩,ext⟩

def utc : Point := ⟨.zonedUTC 0,0⟩

def Copied (r : Realm) (w : World S) (i : ObjectId) (t : World S) :=
  Held r w utc i ∧ ∃ j, Created r w utc j t ∧ Held r t utc j ∧ j ≠ i

theorem copy (h : Held r w utc i) : ∃ t, Copied r w i t ∧ w.extendsHeap t := by
  obtain ⟨j,t,made,held,more⟩ := TemporalRound.create (p := utc) r w (by decide)
  refine ⟨t,⟨h,j,made,held,?_⟩,more⟩
  intro eq
  obtain ⟨_,_,_,_,node⟩ := h.ready
  rw [← eq,made.2.2.1] at node
  cases node

def BeforeBag (r : Realm) (w : World S) (i : ObjectId) (later : Bool) (t : World S) : Prop :=
  if later then Copied r w i t else w = t

def Record (r : Realm) (a : TemporalZoneBag.Kind) (i : ObjectId) (later : Bool)
    (v : V) (w t : World S) : Prop :=
  let year2020 := decide (a ≠ .create)
  ∃ j u, Encoded r w (fields year2020) .timeZone v j u ∧
    Brand (.zoned a) i (.object j) u ∧ BeforeBag r u i later t ∧
    ReadZone t j year2020 v

theorem record {a : TemporalZoneBag.Kind} {later : Bool} (v : V)
    (h : Live r te fn (.zoned a) w) (bound : Bound r (.zoned a) i w)
    (only : later = true → a = .compare) :
    ∃ t, Record r a i later v w t ∧ w.extendsHeap t := by
  obtain ⟨j,u,made,plain,wu⟩ := encoded r w (fields (decide (a ≠ .create))) .timeZone v
  have ready := bound.more wu
  have earlier : ∃ t, BeforeBag r u i later t ∧ u.extendsHeap t := by
    cases later with
    | false => exact ⟨_,rfl,World.unchanged _⟩
    | true =>
      have eq := only rfl
      subst a
      exact copy (ready rfl)
  obtain ⟨t,step,ut⟩ := earlier
  have wt := World.append wu ut
  exact ⟨t,⟨_,_,made,ready.brand _,step,readZone (plain.keep ut) (h.keep wt).clean⟩,wt⟩

end JsProof.Test262.TemporalZoneTypes
