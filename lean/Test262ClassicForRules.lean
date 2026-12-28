import Test262ClassicForMachine

/-!
A transition carries its post-state in every branch. Neither a
false test nor an abrupt body is followed by an increment. Only a
normal body or a continue belonging to this loop advances the head.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicFor
open ForOf (Exit Fault Scalar)
open JsProof.Objects.Properties (truthy)

variable {S : Type} {m : Loop S} {labels : List String}
  {s : S} {prior : Scalar} {p q : Next S}

inductive Begin (m : Loop S) (s : S) : Next S → Prop
  | initFail : m.init s = (.error x,t) → Begin m s (.done ⟨.init,.raised x,t⟩)
  | clone : m.init s = (.ok (),t) → m.copy t = (.error x,u) →
      Begin m s (.done ⟨.copy,.raised x,u⟩)
  | ready : m.init s = (.ok (),t) → m.copy t = (.ok (),u) →
      Begin m s (.more .undef u)

theorem begin_iff : m.enter s = p ↔ Begin m s p := by
  constructor
  · intro eq
    subst p
    unfold Loop.enter
    cases init : m.init s with
    | mk i t =>
      cases i with
      | error => exact .initFail init
      | ok =>
        dsimp only [Loop.clone]
        cases copy : m.copy t with
        | mk c u =>
          cases c with
          | error => exact .clone init copy
          | ok => exact .ready init copy
  · intro h
    cases h with
    | initFail a => rw [Loop.enter,a]
    | clone a b | ready a b => simp only [Loop.enter,Loop.clone,a,b]

inductive Tick (m : Loop S) (labels : List String) (v : Scalar) (s : S) : Next S → Prop
  | abrupt : m.test s = (.error x,t) →
      Tick m labels v s (.done ⟨.test,.raised x,t⟩)
  | no : m.test s = (.ok a,t) → truthy a = false →
      Tick m labels v s (.done ⟨.test,.normal (some v),t⟩)
  | stop : m.test s = (.ok a,t) → truthy a = true →
      m.body t = (e,u) → e.continues labels = false →
      Tick m labels v s (.done ⟨.body,e.fill (some v),u⟩)
  | clone : m.test s = (.ok a,t) → truthy a = true →
      m.body t = (e,u) → e.continues labels = true →
      m.copy u = (.error x,w) →
      Tick m labels v s (.done ⟨.copy,.raised x,w⟩)
  | change : m.test s = (.ok a,t) → truthy a = true →
      m.body t = (e,u) → e.continues labels = true →
      m.copy u = (.ok (),w) → m.increment w = (.error x,z) →
      Tick m labels v s (.done ⟨.increment,.raised x,z⟩)
  | loop : m.test s = (.ok a,t) → truthy a = true →
      m.body t = (e,u) → e.continues labels = true →
      m.copy u = (.ok (),w) → m.increment w = (.ok (),z) →
      Tick m labels v s (.more (e.carried v) z)

theorem Tick.evaluate (h : Tick m labels prior s p) : m.step labels prior s = p := by
  cases h with
  | abrupt a => rw [Loop.step,a]
  | no a b => simp only [Loop.step,a,b,Bool.false_eq_true,↓reduceIte]
  | stop a b c d => simp only [Loop.step,Loop.after,a,b,c,d,Bool.false_eq_true,↓reduceIte]
  | clone a b c d f => simp only [Loop.step,Loop.after,Loop.advance,a,b,c,d,f,↓reduceIte]
  | change a b c d f g | loop a b c d f g =>
      simp only [Loop.step,Loop.after,Loop.advance,a,b,c,d,f,g,↓reduceIte]

theorem tick_total (m : Loop S) (labels : List String) (prior : Scalar) (s : S) :
    ∃ p, Tick m labels prior s p := by
  cases h : m.test s with
  | mk a t =>
    cases a with
    | error => exact ⟨_,.abrupt h⟩
    | ok a =>
      cases yes : truthy a with
      | false => exact ⟨_,.no h yes⟩
      | true =>
        cases b : m.body t with
        | mk e u =>
          cases use : e.continues labels with
          | false => exact ⟨_,.stop h yes b use⟩
          | true =>
            cases co : m.copy u with
            | mk c w =>
              cases c with
              | error => exact ⟨_,.clone h yes b use co⟩
              | ok =>
                cases inc : m.increment w with
                | mk i z =>
                  cases i with
                  | error => exact ⟨_,.change h yes b use co inc⟩
                  | ok => exact ⟨_,.loop h yes b use co inc⟩

theorem tick_iff : m.step labels prior s = p ↔ Tick m labels prior s p := by
  refine ⟨?_,Tick.evaluate⟩
  intro eq
  obtain ⟨q,h⟩ := tick_total m labels prior s
  rw [← eq,h.evaluate]
  exact h

end JsProof.Test262.ClassicFor
