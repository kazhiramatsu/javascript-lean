import Test262ThrowTypeMachine

/-!
Single-command rules keep descriptor capture separate from later
helper mutation. Comparisons observe the selected identities even when
they disagree. A setter must throw from OrdinarySet with the exact RHS.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

def Compared (s : State) (a b : Term) (e : Event) : Prop :=
  ∃ x y, e = .compared x y ∧ a.eval s = some x ∧ b.eval s = some y

theorem compared_iff {s a b e} : compareTerms s a b = some e ↔ Compared s a b e := by
  rw [compareTerms]
  constructor
  · intro ok
    obtain ⟨x,left,ok⟩ := unpack ok
    obtain ⟨y,right,ok⟩ := unpack ok
    cases ok
    exact ⟨x,y,rfl,left,right⟩
  · rintro ⟨x,y,rfl,left,right⟩
    refine repack left ?_
    exact repack right rfl

inductive Step (s : State) : Command → Action → Prop where
  | capture : snapshot s.heap k = some d → s.bind x (.snapshot d) = some t →
      Step s (.capture x k) (.captured k d,t)
  | verify : s.helper = true → ThrowType.verify s.heap k e c restore = some h →
      Step s (.verify k e c restore) (.verified k restore,{s with heap := h})
  | same : Compared s a b e → Step s (.same a b) (e,s)
  | unmapped : calleeGetter thrower = some i → s.bind x (.intrinsic (.object i)) = some t →
      Step s (.unmapped x) (.collected (.object i),t)
  | collect : s.helper = true → s.bind x (.intrinsic s.registry) = some t →
      Step s (.collect x param) (.collected s.registry,t)
  | whenReady : s.ready x = some true → Compared s a b e →
      Step s (.whenReady x a b) (e,s)
  | skipped : s.ready x = some false → Step s (.whenReady x a b) (.skipped,s)
  | access : Raises (rhs s.heap s.strict op).2 k (rhs s.heap s.strict op).1 h →
      Step s (.access k op) (.raised k op,{s with heap := h})

theorem step_iff {s c out} : step s c = some out ↔ Step s c out := by
  constructor
  · intro ok
    cases c with
    | capture =>
      rw [step] at ok
      obtain ⟨d,own,ok⟩ := unpack ok
      obtain ⟨t,bind,ok⟩ := unpack ok
      cases ok
      exact .capture own bind
    | verify =>
      rw [step] at ok
      obtain ⟨_,helper,ok⟩ := unpack ok
      obtain ⟨t,verified,ok⟩ := unpack ok
      cases ok
      exact .verify (guarded helper) verified
    | same =>
      rw [step] at ok
      obtain ⟨e,compared,ok⟩ := unpack ok
      cases ok
      exact .same (compared_iff.mp compared)
    | unmapped =>
      rw [step] at ok
      obtain ⟨i,getter,ok⟩ := unpack ok
      obtain ⟨t,bound,ok⟩ := unpack ok
      cases ok
      exact .unmapped getter bound
    | collect =>
      rw [step] at ok
      obtain ⟨_,helper,ok⟩ := unpack ok
      obtain ⟨t,bound,ok⟩ := unpack ok
      cases ok
      exact .collect (guarded helper) bound
    | whenReady =>
      rw [step] at ok
      obtain ⟨bit,read,ok⟩ := unpack ok
      cases bit with
      | false => cases ok; exact .skipped read
      | true =>
        obtain ⟨e,compared,ok⟩ := unpack ok
        cases ok
        exact .whenReady read (compared_iff.mp compared)
    | access =>
      rw [step] at ok
      obtain ⟨h,raised,ok⟩ := unpack ok
      cases ok
      exact .access (attempt_iff.mp raised)
  · intro tr
    cases tr with
    | capture a b | unmapped a b => rw [step]; refine repack a ?_; exact repack b rfl
    | verify enabled ran | collect enabled ran =>
      rw [step]; refine repack (trust enabled) ?_; exact repack ran rfl
    | same compared => rw [step]; exact repack (compared_iff.mpr compared) rfl
    | skipped read => rw [step]; exact repack read rfl
    | whenReady read compared =>
      rw [step]; refine repack read ?_
      exact repack (compared_iff.mpr compared) rfl
    | access raised => rw [step]; exact repack (attempt_iff.mpr raised) rfl

def Event.Valid : Event → Prop
  | .compared x y => x = y
  | _ => True

theorem holds_iff {e} : Event.holds e = true ↔ e.Valid := by
  cases e with
  | compared a b => exact Test262.Properties.same_iff a b
  | _ => exact ⟨fun _ => trivial,fun _ => rfl⟩

inductive Ran : State → List Command → Output → Prop where
  | done : Ran s [] (.complete [] s)
  | failed : Step s c (.compared x y,t) → x ≠ y →
      Ran s (c::cs) (.failed [] (.compared x y) t)
  | more {e : Event} {out : Output} : Step s c (e,t) → e.Valid → Ran t cs out →
      Ran s (c::cs) (out.prepend e)

theorem execute_iff {s cs out} : execute s cs = some out ↔ Ran s cs out := by
  constructor
  · intro ok
    induction cs generalizing s out with
    | nil => cases ok; exact .done
    | cons c cs ih =>
      rw [execute] at ok
      obtain ⟨⟨e,t⟩,op,ok⟩ := unpack ok
      have done := step_iff.mp op
      change (if e.holds then (do return (← execute t cs).prepend e)
        else some (.failed [] e t)) = some out at ok
      by_cases yes : e.holds = true
      · rw [ite_eq_left yes] at ok
        obtain ⟨r,rest,ok⟩ := unpack ok
        cases ok
        exact .more done (holds_iff.mp yes) (ih rest)
      · rw [ite_eq_right yes] at ok
        cases ok
        cases e with
        | compared _ _ => exact .failed done (fun eq => yes (holds_iff.mpr eq))
        | _ => exact False.elim (yes rfl)
  · intro checked
    induction checked with
    | done => rfl
    | @failed s c a b t cs op diff =>
      rw [execute]
      refine repack (step_iff.mpr op) ?_
      change (if (Event.compared a b).holds then _ else _) = _
      exact ite_eq_right (fun yes => diff ((holds_iff (e := .compared a b)).mp yes))
    | @more s c t cs e out op yes _ ih =>
      rw [execute]
      refine repack (step_iff.mpr op) ?_
      change (if e.holds then (do return (← execute t cs).prepend e) else _) = _
      rw [ite_eq_left (holds_iff.mpr yes)]
      exact repack ih rfl

theorem Ran.unique {s cs a b} (left : Ran s cs a) (right : Ran s cs b) :
    a = b := Option.some.inj ((execute_iff.mpr left).symm.trans (execute_iff.mpr right))
end JsProof.Test262.ThrowType
