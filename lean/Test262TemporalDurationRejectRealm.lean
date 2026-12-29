import Test262TemporalDurationRejectObject

/-!
Give a concrete witness for the joined realm assumptions. Both error
constructors are distinct, and the two extra prototypes lead to the
same Object.prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

namespace Example
open TemporalInvalid.Example (box ctor)
def realm : Realm := { TemporalInvalid.Example.realm with arrayProto := 10 }
def world (s : Site) : World Unit :=
  ⟨⟨[box s.family.name 3,{}, {},ctor s,box s.op.name 5,{},box "constructor" 7,{},
      box "constructor" 9,{},{prototype := some 1},{prototype := some 1}],()⟩,fun _ => none,0⟩

theorem global (s : Site) : Global realm ⟨8,9⟩ s (world s) := by
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨ctor s,rfl,?_⟩,?_,rfl,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide⟩
  · unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (TemporalInvalid.Example.distinct s.op)]
      rfl
  · unfold TemporalInvalid.holder
    cases h : s.op.proto with
    | true => exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

theorem pristine (s : Site) : Pristine realm 11 (world s) :=
  ⟨⟨{},rfl,rfl,fun _ => rfl⟩,
   ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩,
   ⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩

end Example

theorem possible (s : Site) : ∃ r e fn, ∃ w : World Unit, Global r e s w ∧ Pristine r fn w :=
  ⟨_,_,_,_,Example.global s,Example.pristine s⟩

end JsProof.Test262.TemporalDurationReject
