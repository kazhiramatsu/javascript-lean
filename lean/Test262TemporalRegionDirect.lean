import Test262TemporalRegionLoop

/-!
The direct call binds a single object. The prototype, ISO calendar
and named identifier must all be observed on that object. The optional
reassignments of timeZone in a block group use distinct result names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

structure Direct where
  input : Text
  family : Family
  calendar : Text
  zone : Text
  deriving Lean.ToExpr

def Direct.check (p : Direct) :=
  decide (p.family = Family.zonedDateTime ∧ text p.calendar = str "iso8601" ∧
    Region.parse p.input = some p.zone)

def Direct.After (s : Bool) (r : Realm) (h : Clock) (p : Direct)
    {S : Type} (w t : World S) (i : ObjectId) :=
  Made h r .zonedDateTime p.input p.zone w i t ∧ TemporalBuiltin.Bound s "zdt" i ∧
  TemporalNow.Claim.Holds s r .zonedDateTime t i false (.instanceOf p.family) ∧
  TemporalNow.Claim.Holds s r .zonedDateTime t i false (.literal .calendar p.calendar) ∧
  Read r h p.zone w i t ∧ w.extendsHeap t

def Direct.Verified (s : Bool) (p : Direct) :=
  ∀ (S : Type) (r : Realm) (e : Aux) (w : World S), Live r e .zonedDateTime w →
    ∀ h : Clock, (TemporalNow.path "zonedDateTimeISO").Listed ∧
      TemporalBuiltin.Resolved s w.heap r.root r.method (TemporalNow.path "zonedDateTimeISO") ∧
      ∃ i t, Direct.After s r h p w t i

theorem Direct.verified {p : Direct} (ok : p.check = true) (s : Bool) : Direct.Verified s p := by
  unfold check at ok
  rw [decide_eq_true_eq] at ok
  intro S r e w live h
  obtain ⟨i,t,made,wt⟩ := make h r .zonedDateTime w ok.2.2
  obtain ⟨member,iso⟩ := shape s (live.later wt) made
  refine ⟨(TemporalNow.listed .zonedDateTime).1,(live.now.read s).1,i,t,made,
    TemporalBuiltin.bound _ _ _,?_,⟨iso,ok.2.1.symm⟩,accessor (live.later wt) made,wt⟩
  rw [ok.1]
  exact member

theorem Direct.realized {s : Bool} {p : Direct} (ok : Direct.Verified s p) (h : Clock) :
    ∃ i t, Direct.After s TemporalNow.Fixture.realm h p
      (TemporalZone.Fixture.init .zonedDateTime) t i :=
  (ok _ _ _ _ (TemporalZone.Fixture.live _) h).2.2

end JsProof.Test262.TemporalRegion
