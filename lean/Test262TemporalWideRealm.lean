import ObjectTemporalWideAfter
import Test262TemporalResolution
import Test262TemporalGetter
import Test262TemporalTypesDuration

/-!
One heap carries the original since or until operation and the four
Duration members. The receiver and result prototypes are distinct in
the concrete realm, and the accessor is separate from all methods.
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

def api (r : Realm) (ctor fn : ObjectId) : Realm := { r with ctor,fn }

structure Runtime (r : Realm) (w : World S) : Prop where
  clean : TemporalTypes.Clean r w
  table : ∃ ctor g fmt add cmp, r.calls g = true ∧
    HasSlot w.heap (r.prototype .duration) (key "microseconds") (TemporalGetter.field g) ∧
    Live (api r ctor fmt) ⟨.duration,.stringify⟩ w ∧
    Live (api r ctor add) ⟨.duration,.add⟩ w ∧
    Live (api r ctor cmp) ⟨.duration,.compare⟩ w

variable {S : Type} {r : Realm} {s : Site} {w z : World S} {fn : ObjectId}

theorem Runtime.more (ambient : Runtime r w) (ext : w.extendsHeap z) : Runtime r z := by
  obtain ⟨c,g,f,a,k,v,get,fmt,add,cmp⟩ := ambient.table
  exact ⟨ambient.clean.preserved ext,_,_,_,_,_,v,TemporalBrand.keeps ext get,
    fmt.preserved ext,add.preserved ext,cmp.preserved ext⟩

structure Global (r : Realm) (s : Site) (fn : ObjectId) (w : World S) : Prop where
  active : Live r s w
  object : Pristine r fn w
  duration : Runtime r w

theorem Global.more (start : Global r s fn w) (ext : w.extendsHeap z) :
    Global r s fn z :=
  ⟨start.active.preserved ext,start.object.more ext,start.duration.more ext⟩

namespace Example
open TemporalInvalid.Example (box ctor distinct)

def realm : Realm :=
  ⟨⟨0,1,2,3,fun f => if f = .duration then 9 else 4,5,
    fun i => [3,5,7,8,10,11,12,13,14].contains i⟩,6,7⟩

def method (o : Object) (name : String) (id : ObjectId) :=
  o.put (key name) (.data (.object id) true false true)

def root (s : Site) := method (box s.family.name 3) "Duration" 8

def clock :=
  (method (box "add" 12) "toString" 11).put (key "microseconds") (TemporalGetter.field 10)

def world (s : Site) : World Unit :=
  ⟨⟨[root s,{},{},ctor s,box s.op.name 5,{},box "constructor" 7,{},
     method (TemporalBuiltin.Example.owner 9) "compare" 13,clock,{},{},{},{},
     {prototype := some 1}],()⟩,fun _ => none,0⟩

theorem runtime (s : Site) : Runtime realm (world s) := by
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,8,10,11,12,13,rfl,⟨clock,rfl,rfl⟩,?_,?_,?_⟩
  all_goals
    exact ⟨⟨root s,rfl,Object.own_put _ _ _⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl,⟨_,rfl,rfl⟩⟩

theorem possible (s : Site) (other : s.family ≠ .duration) :
    Global realm s 14 (world s) := by
  have name : key s.family.name ≠ key "Duration" := by
    generalize s.family = f at *
    cases f <;> first | decide | exact False.elim (other rfl)
  have slot : realm.prototype s.family = 4 := ite_eq_right other
  refine ⟨⟨⟨root s,rfl,?_⟩,⟨ctor s,rfl,?_⟩,?_,rfl,⟨box _ _,rfl,rfl⟩⟩,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,runtime s⟩
  · rw [root,method,Object.own_put_other _ name]
    exact Object.own_put _ _ _
  · rw [slot]
    unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct s.op)]
      rfl
  · rw [TemporalInvalid.holder,slot]
    cases h : s.op.proto with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

end Example

end JsProof.Test262.TemporalWide
