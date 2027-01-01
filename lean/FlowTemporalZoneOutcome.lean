import FlowTemporalZoneNow
import FlowTemporalInvalidThrow
import FlowTemporalFutureGrowth

/-!
The invalid branch catches a RangeError without clock input or
timestamp allocation. The valid branch passes the actual parse proof
into the clock. An unsupported zone stops before either branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}
open TemporalInfinity (Series Sequence ForEach Step element)
variable {body : A → Plan S} {act : Step S A} {as bs : List A}
open Objects.Temporal.ZoneString (Clock stamp)
open TemporalZone (Realm Block Program store)
variable {time : Clock} {kind : Now.Kind} {env : Realm} {a : Action} {block : Block}
  {p : Program} {sample : ISO.Bounds.Stamp}


def expect (r : TemporalInvalid.Realm) : Action → Plan S
  | .raises => lift (TemporalInvalidComposition.catchRange r)
  | _ => lift (TemporalWorld.ensure false)

theorem expect_iff : Trace (expect r a) w zs () t zt ↔
    a = .raises ∧ TemporalInvalid.Caught r w t ∧ zs = zt := by
  cases a with
  | raises => rw [expect,lift_iff,TemporalInvalidComposition.catch_iff,and_iff_right rfl]
  | normal | observed =>
    simp only [expect,lift_iff,TemporalWorld.ensure_iff]
    exact ⟨(fun bad => by cases bad.1.1),fun bad => nomatch bad.1⟩

def outcome (strict : Bool) (global : Object) (time : Clock) (env : Realm)
    (r : TemporalInvalid.Realm) (kind : Now.Kind) (a : Action) (x : Text) : Plan S :=
  match ok : ZoneString.parse x with
  | none => lift (TemporalWorld.ensure false)
  | some (.invalid _) => expect r a
  | some (.valid z) => now strict global time env r kind a x z ok

theorem outcome_iff :
    Models (S:=S) (outcome strict global time env r kind a x)
      (TemporalZone.Outcome strict time env r kind a x) where
  sound := by
    intro w zs t zt ran
    unfold outcome at ran
    split at ran
    · have bad := (TemporalWorld.ensure_iff.mp (lift_iff.mp ran).1).1
      cases bad
    · rename_i fault bad
      obtain ⟨eq,caught,rfl⟩ := expect_iff.mp ran
      exact ⟨.exception eq bad (TemporalZone.prior bad env r kind w) caught,
        unchangedLabels (TemporalFutureComposition.exception caught).extendsHeap zs⟩
    · rename_i z ok
      exact observed ok ran
  complete := by
    intro w zs t given
    unfold outcome
    cases given with
    | exception eq bad _ caught =>
      split
      · rename_i h; rw [bad] at h; cases h
      · exact ⟨zs,expect_iff.mpr ⟨eq,caught,rfl⟩⟩
      · rename_i v h; rw [bad] at h; cases h
    | success ok read made _ checked =>
      cases read
      split
      · rename_i h; rw [ok] at h; cases h
      · rename_i f h; rw [ok] at h; cases h
      · rename_i v h; rw [ok] at h; cases h
        exact ⟨_,now_iff.mpr ⟨_,made,rfl,checked zs⟩⟩

end JsProof.Test262.TemporalZoneComposition
