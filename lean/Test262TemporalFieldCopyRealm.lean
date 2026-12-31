import Test262TemporalFieldCopyMerge
import Test262TemporalAccessorGet

/-!
A realm per receiver family. Numeric ZonedDateTime assertions use
nine distinct inherited native getters. All the accessors dispatch
through the same prototype as the update method.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

open TemporalInvalid.Example (box)
open TemporalPrecision (Pristine)

def site (f : Family) : Site := ⟨f,.withFields⟩

def index : Part → Nat
  | .year => 0 | .month => 1 | .day => 2
  | .hour => 3 | .minute => 4 | .second => 5
  | .millisecond => 6 | .microsecond => 7 | .nanosecond => 8
  | _ => 9

def numeric := [Part.year,.month,.day,.hour,.minute,.second,.millisecond,.microsecond,.nanosecond]

def realm : Realm :=
  ⟨⟨0,1,10,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 ||
    (11 ≤ i && i < 22)⟩,6,7⟩

def access (k : Part) : TemporalAccessor.Realm :=
  ⟨0,3,realm.prototype,12,13+index k,realm.calls⟩

def proto (f : Family) : Object :=
  if f = .zonedDateTime then
    numeric.foldl (fun p k => p.put k.key (TemporalGetter.field (13+index k))) (box "with" 5)
  else box "with" 5

def ctor := (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 12) true false true)

def world (f : Family) : World Unit :=
  ⟨⟨[box f.name 3,{}, {},ctor,proto f,{},box "constructor" 7,{},box "constructor" 9,{},
    {prototype := some 1},{prototype := some 1}] ++ List.replicate 10 ({} : Object),()⟩,
    fun _ => none,0⟩

structure Home (f : Family) (w : World S) : Prop where
  method : Live realm (site f) w
  clear : Clean realm w
  clean : Pristine realm 11 w
  fields : f = .zonedDateTime → ∀ k : Part, index k < 9 →
    TemporalAccessor.Live (access k) ⟨.zonedDateTime,k.name⟩ w

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}

theorem Home.more (h : Home f w) (ext : w.extendsHeap t) : Home f t :=
  ⟨h.method.preserved ext,h.clear.preserved ext,h.clean.more ext,fun hz k small => (h.fields hz k small).later ext⟩

theorem home (f : Family) : Home f (world f) := by
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,rfl⟩,
    ⟨proto f,rfl,?_⟩,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,?_⟩
  · cases f <;> rfl
  · intro eq k small
    subst f
    refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,
      ⟨proto .zonedDateTime,rfl,?_⟩,rfl,rfl,?_⟩
    all_goals cases k <;> first | rfl | exact False.elim (by revert small; decide)

end JsProof.Test262.TemporalFieldCopy
