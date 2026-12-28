import ObjectIteratorLazy

/-!
Fuel-free meaning of a complete helper segment. The bound counts
only internal steps between requests. Increasing it never changes an
observed yield, an abrupt completion or the retained heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Helper
open Assignment.Closing (Hooks Closed close close_iff)
open Guard (Limit)
open Keyed.Constructor (Reason)
variable {S : Type}

abbrev Stop (S : Type) := Cursor × Outcome S (Option Yielded)

inductive Transition (f : Closure S) (h : Heap S) (p : Point) : Transfer S → Prop where
  | close (rule : action p = .initialClose)
      (closed : Closed f.hooks h f.outer.iterator (.normal none) (exit,t)) :
      Transition f h p (.endAt p.cursor exit,t)
  | outer (rule : action p = .stepOuter want)
      (obtained : Moved f.hooks want f.outer h out)
      (after : outerResult f p.cursor out = some target) : Transition f h p target
  | inner (rule : action p = .stepInner r)
      (obtained : Moved f.hooks true r h out)
      (after : innerResult f p.cursor r out = some target) : Transition f h p target

inductive Reaches (f : Closure S) : Heap S → Point → Nat → Stop S → Prop where
  | done (last : Transition f h p (.endAt c exit,t)) : Reaches f h p 1 (c,exit,t)
  | more (first : Transition f h p (.more next,t)) (rest : Reaches f t next n result) :
      Reaches f h p (n+1) result

variable {f : Closure S} {h t : Heap S} {p : Point} {out : Transfer S} {z : Stop S}
  {budget n : Nat}

theorem tick_iff : tick f h p = some out ↔ Transition f h p out := by
  constructor
  · intro ok
    unfold tick at ok
    cases rule : action p with
    | initialClose =>
      rw [rule] at ok
      obtain ⟨⟨_,_⟩,valid,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .close rule (close_iff.mp valid)
    | stepOuter want =>
      rw [rule] at ok
      obtain ⟨_,got,after⟩ := Assign.bind_some_iff.mp ok
      exact .outer rule (step_iff.mp got) after
    | stepInner r =>
      rw [rule] at ok
      obtain ⟨_,got,after⟩ := Assign.bind_some_iff.mp ok
      exact .inner rule (step_iff.mp got) after
  · intro valid
    cases valid with
    | close rule closed =>
      rw [tick,rule]
      dsimp only
      rw [unwind,close_iff.mpr closed]
      rfl
    | outer rule got after | inner rule got after =>
      rw [tick,rule]
      dsimp only
      rw [got.run]
      exact after

theorem Reaches.run (ok : Reaches f h p n z) (enough : n ≤ budget) :
    drive f h p budget = some z := by
  induction ok generalizing budget with
  | done last =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr last];rfl
  | more first _ ih =>
    cases budget with
    | zero => cases enough
    | succ => rw [drive,tick_iff.mpr first];exact ih (Nat.le_of_succ_le_succ enough)

theorem drive_iff : drive f h p budget = some z ↔ ∃ k, k ≤ budget ∧ Reaches f h p k z := by
  constructor
  · intro ok
    induction budget generalizing h p with
    | zero => cases ok
    | succ n ih =>
      obtain ⟨⟨event,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
      cases event with
      | more next =>
        obtain ⟨k,le,reached⟩ := ih rest
        exact ⟨k+1,Nat.succ_le_succ le,.more (tick_iff.mp got) reached⟩
      | endAt c exit =>
        cases rest
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.done (tick_iff.mp got)⟩
  · rintro ⟨_,enough,reached⟩
    exact reached.run enough

theorem drive_monotone {more} (ok : drive f h p budget = some z) (le : budget ≤ more) :
    drive f h p more = some z := by
  obtain ⟨_,first,reached⟩ := drive_iff.mp ok
  exact reached.run (Nat.le_trans first le)

theorem Reaches.unique {n' z'} (one : Reaches f h p n z) (two : Reaches f h p n' z') : z = z' :=
  Option.some.inj ((one.run (Nat.le_max_left n n')).symm.trans (two.run (Nat.le_max_right n n')))

theorem body_failure {fn v e} {c : Cursor} {read}
    (bad : callUser f h fn v c.index = (.throwValue e,t))
    (returned : Get f.hooks.call t f.outer.iterator Assignment.Closing.returnKey
      (.object f.outer.iterator) t.nodes.length read) :
    callback f h c fn v = some (.endAt c (.throwValue e),
      (Assignment.Closing.invoke f.hooks f.outer.iterator read).2) := by
  unfold callback
  rw [bad]
  change unwind f t c (.throwValue e) = _
  rw [unwind,Assignment.Closing.keep_original returned e]
  rfl

theorem no_outer_close {a why}
    (rule : action p = .stepOuter true)
    (failed : Moved f.hooks true f.outer h (.failed a why,t)) :
    Transition f h p (.endAt p.cursor (failure why),t) := .outer rule failed rfl

theorem close_outer_only {r a e read} (rule : action p = .stepInner r)
    (failed : Moved f.hooks true r h (.failed a (.thrown e),t))
    (returned : Get f.hooks.call t f.outer.iterator Assignment.Closing.returnKey
      (.object f.outer.iterator) t.nodes.length read) :
    Transition f h p (.endAt p.cursor (.throwValue e),
      (Assignment.Closing.invoke f.hooks f.outer.iterator read).2) := by
  apply Transition.inner rule failed
  rw [innerResult,failure,unwind,Assignment.Closing.keep_original returned e]
  rfl

end Helper

end JsProof.Objects.Iteration
