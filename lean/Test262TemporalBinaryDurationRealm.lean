import Test262TemporalBinaryDurationContext

/-!
A concrete heap with the operation and a distinct, callable toString. Each variant has a non-vacuous intrinsic environment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text} {m : Method}

namespace Example
open TemporalInvalid.Example (box ctor distinct)

def realm : Realm :=
  { TemporalDurationReject.Example.realm with calls := fun i => [3,5,7,12].contains i }

def proto (s : Site) : Object :=
  (box s.op.name 5).put (key "toString") (.data (.object 12) true false true)

def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{}, {},ctor s,proto s,{},box "constructor" 7,{},
      {},{},{prototype := some 1},{prototype := some 1},{}],()⟩,fun _ => none,0⟩

theorem separate (m : Method) : key m.site.op.name ≠ key "toString" := by
  cases m with
  | compare | fromBag => decide
  | arithmetic sub | clock sub => cases sub <;> decide

theorem live (m : Method) : Live realm m.site (world m.site) := by
  refine ⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor m.site,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
  · unfold ctor
    cases h : m.site.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (distinct m.site.op)]
      rfl
  · unfold TemporalInvalid.holder
    cases h : m.site.op.proto with
    | true =>
      refine ⟨proto m.site,rfl,?_⟩
      rw [proto,Object.own_put_other _ (separate m)]
      exact Object.own_put _ _ _
    | false =>
      refine ⟨ctor m.site,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

theorem initial (m : Method) : Global realm 11 m (world m.site) := by
  refine ⟨live m,⟨⟨{},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩,
    ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,?_⟩
  intro fam
  have h := (live m).first
  rw [fam] at h
  exact ⟨12,by decide,h,(live m).second,⟨proto m.site,rfl,Object.own_put _ _ _⟩,
    rfl,(live m).error⟩

end Example

end JsProof.Test262.TemporalBinaryDuration
