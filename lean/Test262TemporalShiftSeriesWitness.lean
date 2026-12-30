import Test262TemporalShiftSeriesRealm

/-!
A concrete common heap witnesses all constructor, factory and method
lookups. Separate method identities select addition and subtraction with
one prototype for the entire sequence.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}

open TemporalInvalid.Example (box)

def host (f : Family) : Host :=
  ⟨⟨⟨0,1,2,3,fun g => if g = f then 4 else 9,5,
      fun i => i == 3 || i == 5 || i == 7 || i == 8 || i == 10 || i == 11 || i == 12⟩,6,7⟩,10,
    fun g => if g = f then 3 else 8,fun g => if g = f then 11 else 12⟩

def root (f : Family) :=
  (box "Duration" ((host f).ctor .duration)).put (key f.name) (.data (.object 3) true false true)

def owner (p fn : ObjectId) :=
  (box "from" fn).put (key "prototype") (.data (.object p) false false false)

def methods := (box "add" 5).put (key "subtract") (.data (.object 10) true false true)

def world (f : Family) : World Unit :=
  ⟨⟨[root f,{}, {},owner 4 11,methods,{},box "constructor" 7,{},owner 9 12,{},{},{},{}],
    ()⟩,fun _ => none,0⟩

theorem here (f : Family) : Api (host f) f (world f) := by
  have ctor : (host f).ctor f = 3 := by cases f <;> rfl
  have fn : (host f).factory f = 11 := by cases f <;> rfl
  have proto : (host f).base.prototype f = 4 := by cases f <;> rfl
  have ne : key "from" ≠ key "prototype" := by decide
  constructor
  · rw [ctor]
    exact ⟨root f,rfl,Object.own_put _ _ _⟩
  · rw [ctor,proto]
    exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
  · rw [ctor,fn]
    exact ⟨owner 4 11,rfl,(Object.own_put_other _ ne _).trans (Object.own_put _ _ _)⟩
  · rw [ctor,fn]
    exact ⟨rfl,rfl⟩

theorem other (f : Family) : Api (host f) .duration (world f) := by
  by_cases eq : f = .duration
  · subst f; exact here _
  have ne : key "Duration" ≠ key f.name := by cases f <;> first | decide | contradiction
  have ctor : (host f).ctor .duration = 8 := ite_eq_right (Ne.symm eq)
  have fn : (host f).factory .duration = 12 := ite_eq_right (Ne.symm eq)
  have proto : (host f).base.prototype .duration = 9 := ite_eq_right (Ne.symm eq)
  have diff : key "from" ≠ key "prototype" := by decide
  constructor
  · exact ⟨root f,rfl,(Object.own_put_other _ ne _).trans (Object.own_put _ _ _)⟩
  · rw [ctor,proto]
    exact ⟨owner 9 12,rfl,Object.own_put _ _ _⟩
  · rw [ctor,fn]
    exact ⟨owner 9 12,rfl,(Object.own_put_other _ diff _).trans (Object.own_put _ _ _)⟩
  · rw [ctor,fn]
    exact ⟨rfl,rfl⟩

theorem witness (f : Family) : Context (host f) f (world f) := by
  have proto : (host f).base.prototype f = 4 := by cases f <;> rfl
  have ctor : (host f).ctor f = (host f).base.ctor := by cases f <;> rfl
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,?_,?_,ctor,by change 10 ≠ (5 : Nat); decide⟩
  · intro g eq
    rcases eq with rfl | rfl
    · exact here _
    · exact other _
  · intro sub
    refine ⟨⟨root f,rfl,Object.own_put _ _ _⟩,?_,?_,?_,
      ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩
    · change PrototypeSlot _ 3 ((host f).base.prototype f)
      rw [proto]
      exact ⟨owner 4 11,rfl,Object.own_put _ _ _⟩
    · have same : TemporalInvalid.holder ((host f).atOp sub) (site f sub) = 4 := by
        cases sub <;> exact proto
      rw [same]
      refine ⟨methods,rfl,?_⟩
      cases sub with
      | false =>
        have ne : key "add" ≠ key "subtract" := by decide
        exact (Object.own_put_other _ ne _).trans (Object.own_put _ _ _)
      | true => exact Object.own_put _ _ _
    · cases sub <;> rfl

end JsProof.Test262.TemporalShiftSeries
