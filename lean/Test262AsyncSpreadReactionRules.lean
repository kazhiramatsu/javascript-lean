import Test262AsyncSpreadResumeRules

/-!
Separate rules for all five reaction kinds, with an explicit distinction between a catch that is skipped and an invoked completion handler.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncSpread
open Async (Outcome unitResult)

open AsyncEdge (bind_some guard_true allowed)

/-- A failed assertion ends the callback immediately. No later test is
read. A missing operand in a reached comparison has no derivation. -/
inductive Tests (scene : Scene) (item : Reply) : List Test → Bool → Prop
  | nil : Tests scene item [] true
  | next {x xs verdict} : test scene item x = some true → Tests scene item xs verdict →
      Tests scene item (x::xs) verdict
  | fail {x xs} : test scene item x = some false → Tests scene item (x::xs) false

theorem tests_iff {scene item xs ok} : checkAll scene item xs = some ok ↔ Tests scene item xs ok := by
  constructor
  · intro h
    induction xs with
    | nil => cases h; exact .nil
    | cons x xs ih =>
      rw [checkAll] at h
      obtain ⟨b,one,rest⟩ := bind_some h
      cases b with
      | false => cases rest; exact .fail one
      | true => exact .next one (ih rest)
  · intro h
    induction h with
    | nil => rfl
    | next one _ ih =>
      rw [checkAll,one]
      exact ih
    | fail one => rw [checkAll,one]; rfl

inductive Reaction (p : Program) (fresh : Nat) (d : Data) : Job → Data → List Op → Prop
  | reply {id r t ops} : Complete fresh d id r t ops → Reaction p fresh d (.warm id,r) t ops
  | further {dest r t ops} : Handoff fresh d dest r t ops → Reaction p fresh d (.handoff dest,r) t ops
  | pass {dest r item} : Delivered d r item → Tests p.scene item p.tests true →
      Reaction p fresh d (.check dest,r) {d with tested := some true} [.settle dest unitResult]
  | fail {dest r item} : Delivered d r item → Tests p.scene item p.tests false →
      Reaction p fresh d (.check dest,r) {d with tested := some false}
        [.settle dest (.rejected (.testError 0))]
  | skip (dest v) : Reaction p fresh d (.recover dest,.fulfilled v) d [.settle dest (.fulfilled v)]
  | catchError (dest e) : Reaction p fresh d (.recover dest,.rejected e)
      {d with signals := d.signals ++ [e]} [.settle dest unitResult]
  | success (dest v) : Reaction p fresh d (.done dest,.fulfilled v)
      {d with signals := d.signals ++ [v]} [.settle dest unitResult]
  | failure (dest e) : Reaction p fresh d (.done dest,.rejected e)
      {d with signals := d.signals ++ [e]} [.settle dest unitResult]

variable {p : Program} {fresh : Nat} {d t : Data} {ops : List Op} {job : Job}

theorem reaction_iff :
    dispatch p fresh d job = some (t,ops) ↔ Reaction p fresh d job t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := job
    cases tag with
    | warm => exact .reply (complete_iff.mp h)
    | handoff => exact .further (handoff_iff.mp h)
    | check =>
      rw [dispatch,checkReply] at h
      obtain ⟨item,delivered,next⟩ := bind_some h
      obtain ⟨ok,tested,last⟩ := bind_some next
      cases ok with
      | true => cases last; exact .pass (delivered_iff.mp delivered) (tests_iff.mp tested)
      | false => cases last; exact .fail (delivered_iff.mp delivered) (tests_iff.mp tested)
    | recover =>
      cases r with
      | fulfilled => cases h; exact .skip _ _
      | rejected => cases h; exact .catchError _ _
    | done =>
      cases r with
      | fulfilled => cases h; exact .success _ _
      | rejected => cases h; exact .failure _ _
  · intro h
    cases h with
    | reply ok => exact complete_iff.mpr ok
    | further ok => exact handoff_iff.mpr ok
    | pass arrived checks | fail arrived checks =>
      rw [dispatch,checkReply,delivered_iff.mpr arrived]
      simp only [Option.bind_eq_bind,Option.bind_some]
      rw [tests_iff.mpr checks]
      rfl
    | skip | catchError | success | failure => rfl

theorem record_iff : record p fresh d job = some (t,ops) ↔
    ∃ y, Reaction p fresh d job y ops ∧ t = {y with path := d.path ++ [job.1]} := by
  unfold record
  constructor
  · intro h
    obtain ⟨⟨y,_⟩,exec,last⟩ := bind_some h
    cases last
    exact ⟨y,reaction_iff.mp exec,rfl⟩
  · rintro ⟨_,ok,rfl⟩
    rw [reaction_iff.mpr ok]
    rfl

end JsProof.Test262.AsyncSpread
