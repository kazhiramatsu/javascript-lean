import FlowAsyncParamsCall

/-! A trailing assertion reads either the live numeric counter or the
    function's length descriptor. Preserve the order and leave queued
    reactions intact. Repeated observations compose by concatenation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncParamsComposition
open AsyncParams (World Evaluation Binding Globals Param Term Fault Native Listener)
open AsyncDelegate (Machine Step Turn)
open Flow (Runs)

open AsyncParams (Target)
abbrev Test := Target × Nat

def assertion (p : AsyncParams.Program) : Test → Code Unit
  | (.global x,n) => .read fun w =>
      let actual := AsyncParams.number (AsyncParams.hits x w.scope.writes)
      insist (actual.same (AsyncParams.number n)) (.done ())
  | (.length,n) => .read fun _ =>
      select (AsyncParams.length p.form p.definition.params) fun v =>
        insist (v.same (AsyncParams.number n)) (.done ())

def effects (p : AsyncParams.Program) := Flow.Series.compile (assertion p)

variable {p : AsyncParams.Program} {e : Evaluation} {xs ys : List Test} {s t : Frame}

theorem assertion_iff {x : Test} :
    Runs machine (assertion p x) s () t ↔
      AsyncParams.compareEffect p s.scope x = true ∧ s = t := by
  obtain ⟨target,n⟩ := x
  cases target with
  | global =>
    rw [assertion,Runs.read_iff,insist_iff,Runs.done_iff,and_iff_right rfl]
    exact Iff.rfl
  | length =>
    rw [assertion,Runs.read_iff,AsyncParams.compareEffect,AsyncParams.read_length,Option.any_some]
    rw [select,insist_iff,Runs.done_iff,and_iff_right rfl]

theorem effects_iff : Runs machine (effects p xs) s () t ↔
    xs.all (AsyncParams.compareEffect p s.scope) = true ∧ s = t := by
  induction xs with
  | nil => exact ⟨fun run => ⟨rfl,Flow.Series.empty.mp run⟩,
      fun h => Flow.Series.empty.mpr h.2⟩
  | cons x xs ih =>
    rw [effects,Flow.Series.cons,List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨_,head,tail⟩
      obtain ⟨one,rfl⟩ := assertion_iff.mp head
      obtain ⟨all,rfl⟩ := ih.mp tail
      exact ⟨⟨one,all⟩,rfl⟩
    · rintro ⟨⟨one,all⟩,rfl⟩
      exact ⟨_,assertion_iff.mpr ⟨one,rfl⟩,ih.mpr ⟨all,rfl⟩⟩

theorem effects_append : Runs machine (effects p (xs ++ ys)) s () t ↔
    ∃ mid, Runs machine (effects p xs) s () mid ∧ Runs machine (effects p ys) mid () t :=
  Flow.Series.append

theorem satisfies (valid : p.valid = true) (computed : AsyncParams.evaluate p = some e)
    (external : AsyncParams.observed p e = true) (count : AsyncParams.countOK p e = true) :
    AsyncParams.Facts p e :=
  AsyncParams.facts valid computed
    ⟨(AsyncParams.count_iff valid _).mp count,(AsyncParams.observed_iff valid computed).mp external⟩

end JsProof.Test262.AsyncParamsComposition
