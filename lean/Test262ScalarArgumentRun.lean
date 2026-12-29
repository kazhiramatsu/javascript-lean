import Test262ScalarArgumentStep

/-!
Ordered checks with explicit permission for the only two compilation sites. Traces record the arguments, results and state transitions and can be replayed deterministically in either Script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ScalarArgument
open JsProof.Values JsProof.Objects
open Assignments (ascii)

structure Check where
  call : Call
  arg : Arg
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  checks : List Check
  deriving Repr, Lean.ToExpr

def granted (allow : Bool) (a : Arg) := !a.compiles || allow

def execute (allow strict : Bool) (s : State) (q : Check) : Option State :=
  let (x,t) := q.arg.result strict s
  if granted allow q.arg && q.arg.valid s.scope &&
      Harness.same (serve (x.getD .undef) q.call) q.expected then some t else none

def Observed (allow strict : Bool) (s : State) (q : Check) (t : State) :=
  granted allow q.arg = true ∧ ∃ x,
    Step strict s q.arg x t ∧ Returned (x.getD .undef) q.call q.expected

theorem execute_iff :
    execute allow strict s q = some t ↔ Observed allow strict s q t := by
  unfold execute Observed
  cases result : q.arg.result strict s with
  | mk v u =>
    simp only [Bool.and_eq_true, Harness.same_iff]
    constructor
    · intro eq
      split at eq
      · rename_i ok
        cases eq
        exact ⟨ok.1.1,v,step_iff.mpr ⟨ok.1.2,result⟩,returned_iff.mpr ok.2⟩
      · cases eq
    · rintro ⟨grant,x,done,answer⟩
      obtain ⟨ok,got⟩ := step_iff.mp done
      cases result.symm.trans got
      exact ite_eq_left ⟨⟨grant,ok⟩,returned_iff.mp answer⟩

def run (allow strict : Bool) : State → List Check → Option State
  | s,[] => some s
  | s,q::qs => (execute allow strict s q).bind (fun t => run allow strict t qs)

inductive Trace (allow strict : Bool) : State → List Check → State → Prop where
  | nil : Trace allow strict s [] s
  | cons : Observed allow strict s q t → Trace allow strict t qs u →
      Trace allow strict s (q::qs) u

theorem run_iff :
    run allow strict s qs = some u ↔ Trace allow strict s qs u := by
  induction qs generalizing s with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons q qs ih =>
    rw [run]
    constructor
    · intro ok
      obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .cons (execute_iff.mp first) (ih.mp rest)
    · intro done
      cases done with
      | cons first rest =>
        rw [execute_iff.mpr first]
        exact ih.mpr rest

theorem Trace.deterministic (a : Trace allow strict s qs t)
    (b : Trace allow strict s qs u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem Trace.grows (done : Trace allow strict s qs t) : s.next ≤ t.next := by
  induction done with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    obtain ⟨_,_,step,_⟩ := head
    exact Nat.le_trans step.grows ih

def Program.compiles (p : Program) := p.checks.any (fun q => q.arg.compiles)

theorem Trace.requires (done : Trace allow strict s qs t)
    (need : qs.any (fun q => q.arg.compiles) = true) : allow = true := by
  induction done with
  | nil => cases need
  | @cons s q _ qs _ first _ ih =>
    rw [List.any_cons,Bool.or_eq_true] at need
    cases need with
    | inl yes =>
      have ok := first.1
      rw [granted,yes] at ok
      exact ok
    | inr tail => exact ih tail

theorem dynamic_disabled {p : Program} (need : p.compiles = true) (strict : Bool) :
    run false strict (initial p.setup) p.checks = none := by
  cases done : run false strict (initial p.setup) p.checks with
  | none => rfl
  | some t => exact False.elim (Bool.false_ne_true ((run_iff.mp done).requires need))

def approved (p : Program) :=
  (run p.compiles false (initial p.setup) p.checks).isSome &&
  (run p.compiles true (initial p.setup) p.checks).isSome

def Runs (p : Program) :=
  ∀ strict, ∃ t, Trace p.compiles strict (initial p.setup) p.checks t

theorem approved_iff : approved p = true ↔ Runs p := by
  have single (strict : Bool) :
      (run p.compiles strict (initial p.setup) p.checks).isSome = true ↔
      ∃ t, Trace p.compiles strict (initial p.setup) p.checks t := by
    constructor
    · intro ok
      cases eq : run p.compiles strict (initial p.setup) p.checks with
      | none => rw [eq] at ok;cases ok
      | some t => exact ⟨t,run_iff.mp eq⟩
    · rintro ⟨t,trace⟩
      rw [run_iff.mpr trace]
      rfl
  rw [approved,Bool.and_eq_true,single,single]
  exact ⟨fun both => fun | false => both.1 | true => both.2,fun all => ⟨all false,all true⟩⟩

end JsProof.Test262.ScalarArgument
