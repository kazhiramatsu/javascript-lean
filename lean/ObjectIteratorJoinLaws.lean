import ObjectIteratorJoinMove

/-!
A terminating relation indexed by the exact number of next
requests. The bound on execution is absent from the logical relation.
A later successful execution has exactly the same count, final heap
and normal or abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Join
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Drained (o : Ops S) (r : Ready) :
    Heap S → Bool → Text → Nat → Outcome S Text → Prop where
  | last (step : Taken o r h first acc (.stop c,t)) : Drained o r h first acc 1 (c,t)
  | more (step : Taken o r h first acc (.another next,t))
      (later : Drained o r t false next n out) : Drained o r h first acc (n+1) out

inductive Executes (o : Ops S) (h : Heap S) (self separator : Value) :
    Nat → Outcome S Text → Prop where
  | typeError (ready : Opened o h separator self (.typeError,t)) :
      Executes o h self separator 0 (.typeError,t)
  | thrown (ready : Opened o h separator self (.throwValue e,t)) :
      Executes o h self separator 0 (.throwValue e,t)
  | consume (ready : Opened o h separator self (.normal r,t))
      (stream : Drained o r t true [] n out) : Executes o h self separator n out

variable {o : Ops S} {r : Ready} {h t : Heap S} {first : Bool} {acc : Text}
  {self sep : Value} {n budget m : Nat} {z w : Outcome S Text}

theorem Drained.run (a : Drained o r h first acc n z) (enough : n ≤ budget) :
    scan o r budget h first acc = some z := by
  induction a generalizing budget with
  | last step =>
    cases budget with
    | zero => cases enough
    | succ => rw [scan,tick_iff.mpr step];rfl
  | more step _ ih =>
    cases budget with
    | zero => cases enough
    | succ => rw [scan,tick_iff.mpr step];exact ih (Nat.le_of_succ_le_succ enough)

theorem scan_iff :
    scan o r budget h first acc = some z ↔
      ∃ k, k ≤ budget ∧ Drained o r h first acc k z := by
  constructor
  · intro ok
    induction budget generalizing h first acc with
    | zero => cases ok
    | succ budget ih =>
      obtain ⟨⟨step,t⟩,taken,ok⟩ := Assign.bind_some_iff.mp ok
      cases step with
      | stop c =>
        cases ok
        exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),.last (tick_iff.mp taken)⟩
      | another a =>
        obtain ⟨n,enough,rest⟩ := ih ok
        exact ⟨n+1,Nat.succ_le_succ enough,.more (tick_iff.mp taken) rest⟩
  · rintro ⟨_,enough,a⟩
    exact a.run enough

theorem Executes.agrees (a : Executes o h self sep n z) (enough : n ≤ budget) :
    run o h self sep budget = some z := by
  cases a with
  | typeError ready | thrown ready => rw [run,ready.run];rfl
  | consume ready stream => rw [run,ready.run];exact stream.run enough

theorem run_iff :
    run o h self sep budget = some z ↔ ∃ k, k ≤ budget ∧ Executes o h self sep k z := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,ready,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal r =>
      obtain ⟨k,enough,stream⟩ := scan_iff.mp rest
      exact ⟨k,enough,.consume (prepare_iff.mp ready) stream⟩
    | throwValue => cases rest; exact ⟨_,Nat.zero_le _,.thrown (prepare_iff.mp ready)⟩
    | typeError => cases rest; exact ⟨_,Nat.zero_le _,.typeError (prepare_iff.mp ready)⟩
  · rintro ⟨_,enough,a⟩;exact a.agrees enough

theorem Executes.unique (a : Executes o h self sep n z) (b : Executes o h self sep m w) :
    z = w :=
  Option.some.inj ((a.agrees (Nat.le_max_left n m)).symm.trans (b.agrees (Nat.le_max_right n m)))

theorem Drained.count (a : Drained o r h first acc n z) (b : Drained o r h first acc m w) :
    n = m := by
  induction a generalizing m w with
  | last step =>
    cases b with
    | last => rfl
    | more x => cases Option.some.inj ((tick_iff.mpr step).symm.trans (tick_iff.mpr x))
  | more step _ ih =>
    cases b with
    | last x => cases Option.some.inj ((tick_iff.mpr step).symm.trans (tick_iff.mpr x))
    | more x rest =>
      cases Option.some.inj ((tick_iff.mpr step).symm.trans (tick_iff.mpr x))
      exact congrArg Nat.succ (ih rest)

theorem Executes.count (a : Executes o h self sep n z) (b : Executes o h self sep m w) :
    n = m := by
  cases a with
  | thrown ready | typeError ready =>
    cases b with
    | thrown | typeError => rfl
    | consume other => cases Option.some.inj (ready.run.symm.trans other.run)
  | consume ready stream =>
    cases b with
    | thrown other | typeError other => cases Option.some.inj (ready.run.symm.trans other.run)
    | consume other more =>
      cases Option.some.inj (ready.run.symm.trans other.run)
      exact stream.count more

theorem Executes.minimal (a : Executes o h self sep n z) (short : budget < n) :
    run o h self sep budget = none := by
  cases ok : run o h self sep budget with
  | none => rfl
  | some out =>
    obtain ⟨k,enough,other⟩ := run_iff.mp ok
    have le : n ≤ budget := Nat.le_trans (Nat.le_of_eq (a.count other)) enough
    exact False.elim (Nat.not_lt_of_ge le short)

end JsProof.Objects.Iteration.Join
