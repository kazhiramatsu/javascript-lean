import Test262TemporalWrongGetter

/-!
A concrete, disjoint realization of the intrinsic slots used here.
Methods taking an optional plain time may use different constructors
for the receiver and the test argument. An accessor and a prototype
method can occupy the same prototype without shadowing one another.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

namespace Example
open TemporalInvalid.Example (ctor box)
def auxiliary : Object := TemporalBuiltin.Example.owner 11

def primary (s : Site) (f : Family) := key s.family.name = key f.name

instance (s : Site) (f : Family) : Decidable (primary s f) :=
  inferInstanceAs (Decidable (key s.family.name = key f.name))

def proto (s : Site) (f : Family) := if primary s f then 4 else 11

def realm (s : Site) : Realm :=
  ⟨⟨0,1,2,3,proto s,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 || i == 10 || i == 12 || i == 13⟩,6,7⟩

def err : TypeErrorInfo := ⟨8,9⟩

def additional (s : Site) (t : Target) := if primary s (owner t) then 3 else 10

def root (s : Site) (t : Target) : Object :=
  let main := box s.family.name 3
  if primary s (owner t) then main
  else main.put (key (owner t).name) (.data (.object 10) true false true)

def holder (s : Site) (t : Target) : Object :=
  (box s.op.name 5).put (first t).key (descriptor 12)

def ordinary : Object :=
  ({} : Object).put (key "toString") (.data (.object 13) true false true)

theorem clean (k : Part) : ordinary.own k.key = none := by cases k <;> rfl

def world (s : Site) (t : Target) : World Unit :=
  ⟨⟨[root s t,ordinary,{},ctor s,holder s t,{},box "constructor" 7,{},box "constructor" 9,{},
      auxiliary,holder s t,{},{}],()⟩,fun _ => none,2⟩

theorem noName (op : TemporalInvalid.Op) : TemporalTypes.named (key op.name) = none := by cases op <;> rfl

theorem other (op : TemporalInvalid.Op) (k : Part) : k.key ≠ key op.name := by
  intro eq
  have h := TemporalTypes.named_key k
  rw [eq,noName] at h
  cases h

theorem notProto (k : Part) : k.key ≠ key "prototype" := by
  intro eq
  have h := TemporalTypes.named_key k
  rw [eq] at h
  cases h

theorem atSite (s : Site) : (realm s).prototype s.family = 4 := by
  change proto s s.family = 4
  exact ite_eq_left (show primary s s.family from rfl)

theorem base (s : Site) (t : Target) :
    TemporalBuiltin.ValueSlot (world s t).heap 0 s.family.name 3 := by
  refine ⟨root s t,rfl,?_⟩
  unfold root
  split
  · exact Object.own_put _ _ _
  next different =>
    rw [Object.own_put_other _ (show key s.family.name ≠ key (owner t).name from different)]
    exact Object.own_put _ _ _

theorem global (s : Site) (t : Target) : Global (realm s) err s (world s t) := by
  refine ⟨⟨base s t,?_,?_,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,by change (9 : Nat) ≠ 7; decide⟩
  · rw [atSite]
    refine ⟨ctor s,rfl,?_⟩
    unfold ctor
    cases h : s.op.proto with
    | true => rfl
    | false =>
      change (Object.put _ _ _).own (key "prototype") = _
      rw [Object.own_put_other _ (TemporalInvalid.Example.distinct s.op)]
      rfl
  · unfold TemporalInvalid.holder
    rw [atSite]
    cases h : s.op.proto with
    | true =>
      refine ⟨holder s t,rfl,?_⟩
      rw [holder,Object.own_put_other _ (Ne.symm (other s.op (first t)))]
      exact Object.own_put _ _ _
    | false =>
      refine ⟨ctor s,rfl,?_⟩
      rw [ctor,h]
      exact Object.own_put _ _ _

end Example

end JsProof.Test262.TemporalWrong
