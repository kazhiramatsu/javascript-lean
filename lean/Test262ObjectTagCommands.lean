import Test262ObjectTagErrors

/-!
Every successful assertion has two equal computation results or a
matched exception derivation. Installation, assignment and deletion
retain their effects for all later script commands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def Phase (h : World) (c : Command) (t : World) : Prop :=
  match c with
  | .declare false _ none => t = h
  | .declare true x none => write h x .undef true = some t
  | .declare isLet x (some expr) => ∃ v u, evaluate h expr = some (v,u) ∧ write u x v isLet = some t
  | .assign x expr => ∃ v u, evaluate h expr = some (v,u) ∧ write u x v = some t
  | .install base config attr =>
    ∃ i u, address h base = some (i,u) ∧ attr.write u i config = some t
  | .put base rhs =>
    ∃ i u v s, address h base = some (i,u) ∧ evaluate u rhs = some (v,s) ∧
      Objects.Set call s i tagKey v (.object i) s.nodes.length (.normal true,t)
  | .remove base =>
    ∃ i u, address h base = some (i,u) ∧ Properties.delete u i tagKey = some (.normal true,t)
  | .revoke x => revokeHandle h x = some t
  | .same x y => ∃ v s u, x.Result h v s ∧ y.Result s v u ∧ t = record u (.same v v)
  | .throws test action => ∃ r u, action.Invoked h r u ∧ Raised u test r ∧
      t = record u (.caught test)

def Step (h : World) (c : Command) (t : World) : Prop :=
  Phase h c t ∧ t.extra.invalid = false

variable {h t : World} {c : Command}

theorem phase_iff : phase h c = some t ↔ Phase h c t := by
  cases c with
  | declare isLet x input =>
    cases input with
    | none =>
      cases isLet with
      | true => exact Iff.rfl
      | false =>
        constructor
        · intro ok; cases ok; rfl
        · rintro rfl; rfl
    | some e =>
      rw [phase,Phase]
      constructor
      · intro ok
        obtain ⟨⟨v,u⟩,value,wrote⟩ := unpack ok
        exact ⟨v,u,value,wrote⟩
      · rintro ⟨v,u,value,wrote⟩; exact repack value wrote
  | assign x rhs =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨v,u⟩,value,wrote⟩ := unpack ok
      exact ⟨v,u,value,wrote⟩
    · rintro ⟨v,u,value,wrote⟩; exact repack value wrote
  | install base config attr =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨i,u⟩,addr,changed⟩ := unpack ok
      exact ⟨i,u,addr,changed⟩
    · rintro ⟨i,u,addr,changed⟩; exact repack addr changed
  | put base rhs =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨i,u⟩,addr,ok⟩ := unpack ok
      obtain ⟨⟨v,s⟩,value,ok⟩ := unpack ok
      obtain ⟨⟨r,out⟩,put,ok⟩ := unpack ok
      cases r with
      | normal b =>
        cases b <;> cases ok
        exact ⟨i,u,v,s,addr,value,set_iff.mpr put⟩
      | _ => cases ok
    · rintro ⟨i,u,v,s,addr,value,put⟩; exact repack addr (repack value (repack (set_iff.mp put) rfl))
  | remove base =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨i,u⟩,addr,ok⟩ := unpack ok
      obtain ⟨⟨r,out⟩,removed,ok⟩ := unpack ok
      cases r with
      | normal b => cases b <;> cases ok; exact ⟨i,u,addr,removed⟩
      | _ => cases ok
    · rintro ⟨i,u,addr,removed⟩; exact repack addr (repack removed rfl)
  | revoke => exact Iff.rfl
  | same x y =>
    rw [phase,Phase]
    constructor
    · intro ok
      obtain ⟨⟨v,s⟩,lhs,ok⟩ := unpack ok
      obtain ⟨⟨w,u⟩,rhs,ok⟩ := unpack ok
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases (Properties.same_iff _ _).mp (guarded eq)
      cases ok
      exact ⟨v,s,u,term_iff.mp lhs,term_iff.mp rhs,rfl⟩
    · rintro ⟨v,s,u,lhs,rhs,rfl⟩
      refine repack (term_iff.mpr lhs) (repack (term_iff.mpr rhs)
        (repack (x := ()) ?_ rfl))
      rw [(Properties.same_iff v v).mpr rfl]; rfl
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
      rw [matches_iff.mpr caught]; rfl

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
    rw [decide_eq_true valid]; rfl
end JsProof.Test262.ObjectTag
