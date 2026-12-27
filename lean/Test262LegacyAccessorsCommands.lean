import Test262LegacyAccessorsHelper
import Test262LegacyAccessorsErrors

/-!
Ordered declarations, assignments, calls and checks. Every successful
command includes a post-state free of unsupported operations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Legacy (Method Side)
open ObjectLineage (globalId objectParent functionParent)
open ObjectBox (Brand)

def Phase (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .declare _ none => t = h
  | .declare x (some e) | .assign (some x) e => ∃ v s, e.Normal h v s ∧ assign s x v = some t
  | .assign none e => ∃ v, e.Normal h v t
  | .same x y => ∃ v s u, x.Normal h v s ∧ y.Normal s v u ∧ t = record u (.same v v)
  | .throws test action => ∃ r u, action.Executed h r u ∧ Raised u test r ∧
      t = record u (.caught test)
  | .verify x k wanted => Verified h x k wanted t

def Step (h : World) (c : Command) (t : World) : Prop :=
  Phase h c t ∧ t.extra.invalid = false

variable {h t : World} {c : Command}

theorem phase_iff : phase h c = some t ↔ Phase h c t := by
  cases c with
  | declare x init =>
    cases init with
    | none =>
      constructor
      · intro ok; cases ok; rfl
      · rintro rfl; rfl
    | some e =>
      rw [phase,Phase]
      constructor
      · intro ok
        obtain ⟨⟨v,s⟩,ran,write⟩ := unpack ok
        exact ⟨v,s,term_iff.mp ran,write⟩
      · rintro ⟨v,s,ran,write⟩
        exact repack (term_iff.mpr ran) write
  | assign dest e =>
    cases dest with
    | some x =>
      rw [phase,Phase]
      constructor
      · intro ok
        obtain ⟨⟨v,s⟩,ran,write⟩ := unpack ok
        exact ⟨v,s,term_iff.mp ran,write⟩
      · rintro ⟨v,s,ran,write⟩
        exact repack (term_iff.mpr ran) write
    | none =>
      rw [phase,Phase]
      constructor
      · intro ok
        obtain ⟨⟨v,s⟩,ran,done⟩ := unpack ok
        cases done
        exact ⟨v,term_iff.mp ran⟩
      · rintro ⟨v,ran⟩
        exact repack (term_iff.mpr ran) rfl
  | same x y =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,lhs,ok⟩ := unpack ok
      obtain ⟨⟨w,u⟩,rhs,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      cases (Properties.same_iff _ _).mp (guarded same)
      cases ok
      exact ⟨v,s,u,term_iff.mp lhs,term_iff.mp rhs,rfl⟩
    · rintro ⟨v,s,u,lhs,rhs,rfl⟩
      refine repack (term_iff.mpr lhs) (repack (term_iff.mpr rhs)
        (repack (x := ()) ?_ rfl))
      rw [(Properties.same_iff v v).mpr rfl]
      rfl
  | throws test action =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨r,u⟩,ran,ok⟩ := unpack ok
      obtain ⟨_,caught,ok⟩ := unpack ok
      cases ok
      exact ⟨r,u,call_iff.mp ran,matches_iff.mp (guarded caught),rfl⟩
    · rintro ⟨r,u,ran,caught,rfl⟩
      refine repack (call_iff.mpr ran) (repack (x := ()) ?_ rfl)
      rw [matches_iff.mpr caught]
      rfl
  | verify => exact verify_iff

theorem step_iff : step h c = some t ↔ Step h c t := by
  rw [step]
  constructor
  · intro ok
    obtain ⟨s,ran,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    exact ⟨phase_iff.mp ran,of_decide_eq_true (guarded valid)⟩
  · rintro ⟨ran,valid⟩
    refine repack (phase_iff.mpr ran) (repack (x := ()) ?_ rfl)
    rw [decide_eq_true valid]
    rfl
end JsProof.Test262.LegacyAccessors
