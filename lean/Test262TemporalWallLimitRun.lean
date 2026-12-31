import Test262TemporalWallLimitFactory
import Test262TemporalWallLimitRelative

/-!
Keep the method descriptor and error prototype in the shared heap. The witness discharges all descriptor, option and constructor hypotheses. Every successful verification here reports a draft boundary and a separate guarded execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWallLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Live Site Caught)
open TemporalRelativeReject (Method Action)
open WallLimit (Policy Boundary)
variable {S : Type} {w t v z : World S} {x : Text} {i j fn : ObjectId}
variable {strict : Bool} {r : Realm} {a : Action}
variable {s : Site} {p : Program} {policy : Policy} {ignore : Bool}
open TemporalBuiltin (Resolved)
open TemporalInvalid (New Ready Invoked)

structure Initial (r : Realm) (fn : ObjectId) (s : Site) (w : World S) : Prop where
  live : Live r s w
  options : TemporalPrecision.Pristine r fn w
  fields : TemporalTypes.Clean r w
  ctor : r.calls r.ctor = true

open TemporalDurationReject.Example in
theorem witness (s : Site) : Initial realm 11 s (world s) :=
  ⟨(global _).site,⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{prototype := some 1},rfl,rfl,fun _ => rfl⟩⟩,
    ⟨{},rfl,rfl,fun _ => rfl⟩,rfl⟩

def Executed (strict : Bool) (r : Realm) (fn : ObjectId) (w z : World S) : Program → Prop
  | .member op a x => Member strict r w op a x z
  | .compare a x => Compare strict r w a x z
  | .factory x y => Factory strict r fn w x y z
  | .relative a b m u x => Relative strict r fn w (action m u) a b x z

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ ∀ (S : Type) (r : Realm) (fn : ObjectId) (w : World S),
    Initial r fn p.site w → ∃ z, Executed strict r fn w z p

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check.eq_def,Bool.and_eq_true] at ok
  refine ⟨TemporalBuiltin.listed ok.1,?_⟩
  intro S r fn w initial
  have test := ok.2
  cases p with
  | member op input arg =>
    change (supported op && TemporalInvalid.appropriate .zonedDateTime input &&
      WallLimit.check false arg) = true at test
    simp only [Bool.and_eq_true] at test
    exact member strict initial.live test.1.1 test.1.2 test.2
  | compare input arg =>
    obtain ⟨ctor,bound⟩ := Bool.and_eq_true_iff.mp test
    exact compare strict initial.live ctor bound
  | factory x y =>
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp test
    exact factoryRun strict initial.live initial.options one two
  | relative first second m unit arg =>
    have home : TemporalRelativeReject.Home r fn (action m unit) w :=
      ⟨initial.live,initial.options,initial.fields,initial.ctor⟩
    obtain ⟨other,bad⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨args,good⟩ := Bool.and_eq_true_iff.mp other
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp args
    exact relativeRun strict home one two good rfl bad

open TemporalDurationReject.Example in
theorem realized (h : Verified strict p) :
    ∃ z, Executed strict realm 11 (world p.site) z p :=
  h.2 _ _ _ _ (witness p.site)

end JsProof.Test262.TemporalWallLimit
