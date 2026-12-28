import Test262AsyncGeneratorBrandStart

/-!
The rejection handler must inspect the exception of the corresponding
request. The aggregate stores each answer at its own index. It neither
decrements the count on a rejection nor fulfills before the last answer.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorBrand
open Async (Outcome unitResult)

inductive Inspection (i : Nat) : Target → Outcome → Outcome → Prop
  | unexpected {x v} : Inspection i x (.fulfilled v) (.rejected (.testError i))
  | exactType : Inspection i .type (.rejected (.object i)) unitResult
  | superType : Inspection i .error (.rejected (.object i)) unitResult
  | otherType : Inspection i .range (.rejected (.object i)) (.rejected (.testError i))

theorem inspection_iff {i x r a} : inspect i x r = some a ↔ Inspection i x r a := by
  constructor
  · intro h
    cases r with
    | fulfilled => cases h; exact .unexpected
    | rejected v =>
      cases v with
      | object j =>
        by_cases eq : j = i
        · subst j
          change inspect i x (fault i) = _ at h
          rw [handler] at h
          cases h
          cases x
          · exact .exactType
          · exact .otherType
          · exact .superType
        · rw [inspect] at h
          obtain ⟨_,good,_⟩ := AsyncEdge.bind_some h
          exact False.elim (eq (AsyncEdge.guard_true good))
      | _ => cases h
  · intro h
    cases h with
    | unexpected => rfl
    | _ => rw [inspect,AsyncEdge.allowed rfl]; rfl

inductive Delivery (n : Nat) (s : Actor) : Job → Actor → Ops → Prop
  | childReady {i x r a} : Inspection i x r a →
      Delivery n s (.inspect i x,r) s [.settle (child i) a]
  | reject {i e} :
      Delivery n s (.collect i,.rejected e) s
        [.settle (group n) (.rejected e),.settle (hidden n i) unitResult]
  | finish {i v} : s.remaining = 1 →
      Delivery n s (.collect i,.fulfilled v)
        {s with remaining := 0,values := s.values ++ [(i,v)]}
        [.settle (group n) (.fulfilled (.object n)),.settle (hidden n i) unitResult]
  | store {i v k} : s.remaining = k+2 →
      Delivery n s (.collect i,.fulfilled v)
        {s with remaining := k+1,values := s.values ++ [(i,v)]}
        [.settle (hidden n i) unitResult]
  | ignore {v} : Delivery n s (.pass,.fulfilled v) s [.settle (passed n) unitResult]
  | propagate {e} : Delivery n s (.pass,.rejected e) s [.settle (passed n) (.rejected e)]
  | report {v} : Delivery n s (.done,.fulfilled v) {s with reports := s.reports ++ [v]}
      [.settle (terminal n) unitResult]
  | reportFailure {v} : Delivery n s (.done,.rejected v) {s with reports := s.reports ++ [v]}
      [.settle (terminal n) unitResult]

theorem delivery_iff {n s j t ops} : react n s j = some (t,ops) ↔ Delivery n s j t ops := by
  constructor
  · intro h
    obtain ⟨k,r⟩ := j
    cases k with
    | inspect i x =>
      rw [react] at h
      obtain ⟨_,found,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .childReady (inspection_iff.mp found)
    | collect i =>
      cases r with
      | rejected => cases h; exact .reject
      | fulfilled v =>
        rw [react,receive] at h
        cases count : s.remaining with
        | zero => rw [count] at h; cases h
        | succ k =>
          rw [count] at h
          cases k with
          | zero => cases h; exact .finish count
          | succ k => cases h; exact .store count
    | pass =>
      cases r <;> cases h
      · exact .ignore
      · exact .propagate
    | done =>
      cases r <;> cases h
      · exact .report
      · exact .reportFailure
  · intro h
    cases h with
    | childReady i => rw [react,inspection_iff.mpr i]; rfl
    | finish count | store count => rw [react,receive,count]; rfl
    | _ => rfl

inductive Reaction (p : Program) (k : Nat) (s : Log) (j : Job) : Log → Ops → Prop
  | append {t ops} : Delivery p.calls.length s.actor j t ops →
      Reaction p k s j ⟨t,s.jobs ++ [j]⟩ ops

theorem reaction_iff {p : Program} {k s j t ops} :
    p.advance k s j = some (t,ops) ↔ Reaction p k s j t ops := by
  constructor
  · intro h
    unfold Program.advance at h
    obtain ⟨⟨_,_⟩,delivered,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .append (delivery_iff.mp delivered)
  · rintro ⟨h⟩
    rw [Program.advance,delivery_iff.mpr h]
    rfl

end JsProof.Test262.AsyncGeneratorBrand
