import FlowPartial

/-!
Sequential composition with a policy and a fault boundary. An intermediate
postcondition can use the actual result and world of the first plan. The
second plan has no obligations unless the first one returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow

open Conditions

variable {W Q R A B : Type} {m : System W Q R} {p : Plan W Q R A}
  {s t : W} {f : Fault W Q} {k : A → Plan W Q R B} {post : Post W A}
  {goal : Post W B} {a : Partial.Summary W Q R}

theorem Conditions.Fails.bind_iff :
    Fails m (p.bind k) s f ↔ Fails m p s f ∨
      ∃ x t, Runs m p s x t ∧ Fails m (k x) t f := by
  constructor
  · intro h
    induction p generalizing s with
    | done x => exact .inr ⟨x,s,.done,h⟩
    | blocked => cases h; exact .inl .unsupported
    | read g ih =>
      cases h with
      | read bad =>
        rcases ih s bad with first | ⟨x,t,ran,last⟩
        · exact .inl (.read first)
        · exact .inr ⟨x,t,.read ran,last⟩
    | write _ _ ih =>
      cases h with
      | write bad =>
        rcases ih bad with first | ⟨x,t,ran,last⟩
        · exact .inl (.write first)
        · exact .inr ⟨x,t,.write ran,last⟩
    | request _ _ ih =>
      cases h with
      | denied no => exact .inl (.denied no)
      | inside ok bad => exact .inl (.inside ok bad)
      | after ok ran bad =>
        rcases ih _ bad with first | ⟨x,t,tail,last⟩
        · exact .inl (.after ok ran first)
        · exact .inr ⟨x,t,.request ok ran tail,last⟩
  · rintro (bad|⟨x,t,ran,last⟩)
    · exact bad.before
    · exact Fails.follow ran last

namespace Partial

theorem Local.bind_iff :
    Local m a (p.bind k) goal s ↔ Local m a p (fun x t => Local m a (k x) goal t) s := by
  induction p generalizing s with
  | done | blocked => rfl
  | read g ih => exact ih s
  | write _ _ ih => exact ih
  | request _ _ ih =>
    constructor
    · rintro ⟨permit,pre,next⟩
      exact ⟨permit,pre,fun r t ok => (ih r).mp (next r t ok)⟩
    · rintro ⟨permit,pre,next⟩
      exact ⟨permit,pre,fun r t ok => (ih r).mpr (next r t ok)⟩

theorem Local.consequence {goal : Post W A} (ok : Local m a p post s)
    (next : ∀ x t, post x t → goal x t) : Local m a p goal s := by
  induction p generalizing s with
  | done => exact next _ _ ok
  | blocked => exact ok
  | read _ ih => exact ih s ok
  | write _ _ ih => exact ih ok
  | request _ _ ih => exact ⟨ok.1,ok.2.1,fun r _ h => ih r (ok.2.2 _ _ h)⟩

theorem Valid.bind_iff :
    Valid m (p.bind k) goal s ↔ Valid m p (fun x t => Valid m (k x) goal t) s := by
  constructor
  · intro ok
    obtain ⟨left,right⟩ := RequestInvariant.bind_iff.mp ok.policy
    refine ⟨left,fun _ bad => ok.supported _ bad.before,?_⟩
    intro x t ran
    exact ⟨right x t ran,fun _ bad => ok.supported _ (Fails.follow ran bad),
      fun _ _ last => ok.result _ _ (ran.bind last)⟩
  · intro ok
    refine ⟨RequestInvariant.bind_iff.mpr ⟨ok.policy,fun _ _ ran => (ok.result _ _ ran).policy⟩,?_,?_⟩
    · intro f bad
      rcases Fails.bind_iff.mp bad with first | ⟨x,t,ran,last⟩
      · exact ok.supported _ first
      · exact (ok.result _ _ ran).supported _ last
    · intro y u both
      obtain ⟨x,t,ran,last⟩ := Runs.bind_iff.mp both
      exact (ok.result x t ran).result y u last

theorem Valid.consequence {goal : Post W A} (ok : Valid m p post s)
    (next : ∀ x t, post x t → goal x t) : Valid m p goal s :=
  ⟨ok.policy,ok.supported,fun x t ran => next x t (ok.result x t ran)⟩

theorem Valid.bind (first : Valid m p post s)
    (rest : ∀ x t, post x t → Valid m (k x) goal t) : Valid m (p.bind k) goal s :=
  bind_iff.mpr (first.consequence rest)

end Partial
end JsProof.Flow
