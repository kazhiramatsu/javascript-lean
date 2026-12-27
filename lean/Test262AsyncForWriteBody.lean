import Test262AsyncForWriteInput

/-! Distinguish interruption at assignment from failure inside the body.
    A normal completion witnesses each harness operation, in order, and
    the actual final increment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (State Action Test bind_normal_iff then_normal_iff sequence_iff
  unknown_bind abrupt_bind normal_bind)

theorem checked {b s t} (h : (Destructuring.checked b).run s = some (.ok (),t)) :
    b = true ∧ t = AsyncForBinding.asserted s := by
  cases b <;> cases h
  exact ⟨rfl,rfl⟩

theorem names_exact {keys xs s t} (h : (names keys xs).run s = some (.ok (),t)) :
    keys = xs.map Destructuring.Key.name ∧ t.checks = s.checks + xs.length := by
  induction keys generalizing s xs with
  | nil =>
    cases xs <;> cases h
    exact ⟨rfl,rfl⟩
  | cons key rest ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      rw [names] at h
      obtain ⟨_,first,more⟩ := then_normal_iff.mp h
      obtain ⟨ok,rfl⟩ := checked first
      obtain ⟨keys,count⟩ := ih more
      refine ⟨?_,?_⟩
      · rw [of_decide_eq_true ok,keys]; rfl
      · rw [count,List.length_cons,Nat.add_comm xs.length,← Nat.add_assoc]; rfl

def Matches (s : State) (plan : Names) : Prop :=
  ∃ id fields u, (Destructuring.Write.objectFields plan.source).run s = some (.ok (id,fields),u) ∧
    fields.map Prod.fst = plan.keys.map Destructuring.Key.name

theorem named_visible {s t plan} (h : (named plan).run s = some (.ok (),t)) : Matches s plan := by
  unfold named at h
  obtain ⟨⟨id,fields⟩,u,read,h⟩ := bind_normal_iff.mp h
  obtain ⟨_,_,more⟩ := then_normal_iff.mp h
  exact ⟨id,fields,u,read,(names_exact more).1⟩

theorem body_end {s t p} (h : (countBody p).run s = some (.ok (),t)) :
    (∀ plan, p.names = some plan → Matches s plan) ∧
    ∃ u, (Destructuring.test false (.bump "iterCount")).run u = some (.ok (),t) ∧
      (p.names = none ∧ u = s ∨ ∃ plan, p.names = some plan ∧ (named plan).run s = some (.ok (),u)) := by
  unfold countBody at h
  cases keys : p.names <;> rw [keys] at h
  · exact ⟨(fun _ bad => by cases bad),s,h,.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨u,read,more⟩ := then_normal_iff.mp h
    exact ⟨(fun plan eq => by cases eq; exact named_visible read),u,more,.inr ⟨_,rfl,read⟩⟩

theorem either_step {a b : Action Unit} {s r t} :
    (do a; b : Action Unit).run s = some (r,t) ↔
    (∃ e, r = .error e ∧ a.run s = some (.error e,t)) ∨
      ∃ u, a.run s = some (.ok (),u) ∧ b.run u = some (r,t) := by
  change (a >>= fun _ => b).run s = _ ↔ _
  constructor
  · intro h
    cases step : a.run s with
    | none => rw [unknown_bind step] at h; cases h
    | some pair =>
      rcases pair with ⟨exit,u⟩
      cases exit with
      | error e =>
        rw [abrupt_bind step] at h
        cases h
        exact .inl ⟨e,rfl,rfl⟩
      | ok v =>
        cases v
        rw [normal_bind step] at h
        exact .inr ⟨u,rfl,h⟩
  · rintro (⟨e,rfl,first⟩ | ⟨u,first,more⟩)
    · exact abrupt_bind first _
    · rw [normal_bind first]
      exact more

inductive Applied (strict helpers : Bool) (p : Program) (x : Input) : Exit → State → Prop where
  | interrupted :
      (Destructuring.Write.pattern strict p.loop.target x.value).run x.data =
        some (.error e,t) →
      Applied strict helpers p x (.error e) t
  | bodyError :
      (Destructuring.Write.pattern strict p.loop.target x.value).run x.data =
        some (.ok (),assigned) →
      (Destructuring.commands (Destructuring.Write.observe helpers) p.loop.body).run assigned =
        some (.error e,t) →
      Applied strict helpers p x (.error e) t
  | observed :
      (Destructuring.Write.pattern strict p.loop.target x.value).run x.data =
        some (.ok (),assigned) →
      Destructuring.Sequence (Destructuring.Write.observe helpers) assigned p.loop.body seen →
      (countBody p).run seen = some (r,t) → Applied strict helpers p x r t

variable {p : Program} {strict helpers : Bool} {x : Input} {r : Exit} {t : State}

theorem applied_iff : (iteration strict helpers p x.value).run x.data = some (r,t) ↔
    Applied strict helpers p x r t := by
  rw [iteration,Destructuring.Write.iteration,either_step]
  constructor
  · rintro (⟨e,rfl,bad⟩ | ⟨seen,first,count⟩)
    · rcases either_step.mp bad with ⟨_,eq,first⟩ | ⟨_,first,more⟩
      · cases eq; exact .interrupted first
      · exact .bodyError first more
    · obtain ⟨_,assigned,observed⟩ := then_normal_iff.mp first
      exact .observed assigned (sequence_iff.mp observed) count
  · intro h
    cases h with
    | interrupted bad => exact .inl ⟨_,rfl,either_step.mpr (.inl ⟨_,rfl,bad⟩)⟩
    | bodyError first bad => exact .inl ⟨_,rfl,either_step.mpr (.inr ⟨_,first,bad⟩)⟩
    | observed first seen count =>
      exact .inr ⟨_,then_normal_iff.mpr ⟨_,first,sequence_iff.mpr seen⟩,count⟩

theorem Applied.normal (h : Applied strict helpers p x (.ok ()) t) :
    ∃ assigned seen,
      (Destructuring.Write.pattern strict p.loop.target x.value).run x.data =
        some (.ok (),assigned) ∧
      Destructuring.Sequence (Destructuring.Write.observe helpers) assigned p.loop.body seen ∧
      (∀ plan, p.names = some plan → Matches seen plan) ∧
      (countBody p).run seen = some (.ok (),t) := by
  cases h with
  | observed first checks count => exact ⟨_,_,first,checks,(body_end count).1,count⟩

theorem Applied.first_error {e : Destructuring.Error} {d : State}
    (h : Applied strict helpers p x r t)
    (bad : (Destructuring.Write.pattern strict p.loop.target x.value).run x.data =
      some (.error e,d)) : r = .error e ∧ t = d := by
  cases h with
  | interrupted seen => cases (seen.symm.trans bad); exact ⟨rfl,rfl⟩
  | bodyError first | observed first => cases (first.symm.trans bad)

end JsProof.Test262.AsyncForWrite
