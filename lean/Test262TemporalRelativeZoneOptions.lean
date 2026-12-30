import Test262TemporalRelativeZoneArithmetic

/-!
Follow both levels of option reads. On rejection at timeZone, the
year and remaining outer options are outside the execution trace.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {m : Method} {x : Text} {strict bad : Bool} {q : Zone}

open Objects.Temporal.Options (Field)
open TemporalPrecision (Seen)
open TemporalRelativeReject (Earlier trace)

def options (m : Method) (bag : ObjectId) := (action m).options (.object bag)

structure Before (w : World S) (m : Method) (id bag : ObjectId) : Prop where
  prior : Earlier w id (action m) (.object bag)
  relative : Seen w id (options m bag) .relativeTo
  value : (options m bag).lookup .relativeTo = .object bag

def After (w : World S) (m : Method) (id bag : ObjectId) : Prop :=
  let b := options m bag
  match m with
  | .compare => True
  | .total => Seen w id b .unit ∧ b.lookup .unit = .primitive (.text (ascii "months")) ∧
      Options.unitName (action m).unit = some .month
  | .round => Seen w id b .roundingIncrement ∧ b.lookup .roundingIncrement = .undef ∧
      Seen w id b .roundingMode ∧ b.lookup .roundingMode = .undef ∧
      Seen w id b .smallestUnit ∧ b.lookup .smallestUnit = .undef ∧
      Options.unitName (action m).unit = some .month

theorem reads (home : Home r fn (action m) w)
    (node : w.heap.node i = some ((options m j).object r fn)) :
    Before w m i j ∧ After w m i j := by
  have seen := TemporalPrecision.visible home.clean node
  refine ⟨⟨?_,seen _,rfl⟩,?_⟩
  · intro eq
    change m = .round at eq
    subst m
    exact ⟨seen _,rfl,by decide⟩
  · cases m with
    | compare => trivial
    | total => exact ⟨seen _,rfl,by decide⟩
    | round => exact ⟨seen _,rfl,seen _,rfl,seen _,rfl,by decide⟩

inductive Outcome (r : Realm) (w : World S) (m : Method) (id bag : ObjectId)
    (x : Text) : Bool → World S → Prop where
  | fail {err} {z : World S} : Convert w bag start x (.invalid err) →
      .year ∉ TemporalZoneBag.trace (.invalid err) →
      (∀ q, ¬Convert w bag start x (.valid q)) →
      Field.unit ∉ trace m → Field.roundingIncrement ∉ trace m →
      Caught r w z → Outcome r w m id bag x true z
  | normal {q : Zone} {z : World S} {value : V} : Convert w bag start x (.valid q) →
      After w m id bag → Difference q → Returned r w m value z →
      Outcome r w m id bag x false z

theorem outcome (home : Home r fn (action m) w)
    (node : w.heap.node i = some ((options m j).object r fn))
    (nested : TemporalTypes.Stored r (start.bag x) j w) (ok : accepted bad x = true) :
    Before w m i j ∧ ∃ z, Outcome r w m i j x bad z ∧ w.extendsHeap z := by
  obtain ⟨prior,after⟩ := reads home node
  obtain ⟨v,ok⟩ := verdict ok
  obtain ⟨allowed,agrees⟩ := Bool.and_eq_true_iff.mp ok
  have resolved := TemporalZoneBag.converted allowed nested home.fields
  refine ⟨prior,?_⟩
  cases v with
  | invalid why =>
    change bad = true at agrees
    subst bad
    obtain ⟨year,stop⟩ := TemporalZoneBag.stops resolved
    obtain ⟨z,err,more⟩ := TemporalInvalid.caught home.live
    exact ⟨z,.fail resolved year stop (by cases m <;> decide) (by cases m <;> decide) err,more⟩
  | valid q =>
    obtain ⟨ok,last⟩ := Bool.and_eq_true_iff.mp agrees
    have eq : bad = false := by cases bad <;> first | rfl | cases ok
    subst bad
    have cert := difference resolved last
    obtain ⟨value,z,res,more⟩ := complete r w m cert
    exact ⟨z,.normal resolved after cert res,more⟩

end JsProof.Test262.TemporalRelativeZone
