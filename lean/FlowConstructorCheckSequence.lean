import FlowConstructorCheckNew

/-!
Each new expression resolves its own alias or receiver and consumes
its own arguments. Only the leading probe chooses the method table,
which stays fixed even when a later target uses a different root.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ConstructorCheck
open Constructors
open Properties (Table Method)
open Values (Text Number)
open Flow (Runs)

variable {A B : Type} {sys : Flow.System Nat Empty Unit}
  {n m k : Nat} {now : Number} {p : Path} {a : Attempt} {form : Probe}
  {table : Table} {entry : Method} {names : List String}

variable {xs ys : List Statement}

def step (table : Table) (now : Number) : Statement → Code Unit
  | .attempt a => attempt table now a
  | .probe .. => .blocked "unexpected nested isConstructor probe"

def trials (table : Table) (now : Number) (xs : List Statement) : Code Unit :=
  Flow.Series.compile (step table now) xs

theorem trials_iff :
    Runs sys (trials table now xs) n () m ↔ Attempts table now xs n m := by
  unfold trials
  induction xs generalizing n with
  | nil => exact ⟨fun run => by cases run; exact .done,fun ok => by cases ok; exact .done⟩
  | cons head rest ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,first,tail⟩
      cases head with
      | probe => cases first
      | attempt => exact .next (attempt_iff.mp first) (ih.mp tail)
    · intro ok
      cases ok with
      | next first tail => exact ⟨_,attempt_iff.mpr first,ih.mpr tail⟩

theorem trials_trace :
    Trace (trials table now xs) n () m ↔ Attempts table now xs n m :=
  trace_iff.trans trials_iff

theorem trials_append :
    Trace (trials table now (xs ++ ys)) n () m ↔
      ∃ mid, Trace (trials table now xs) n () mid ∧ Trace (trials table now ys) mid () m :=
  Flow.Series.trace_append

def consumed : List Statement → Nat
  | [] => 0
  | .attempt a :: rest => allocationCount a.arguments + consumed rest
  | .probe .. :: rest => consumed rest

theorem effects (steps : Attempts table now xs n m) : m = n + consumed xs := by
  induction steps with
  | done => rfl
  | next ran _ ih =>
    cases ran with
    | rejects _ _ args _ => rw [consumed,← Nat.add_assoc,← allocations args]; exact ih

theorem replay {time : Number} (run : Trace (trials table now xs) n () m) (start : Nat) :
    Trace (trials table time xs) start () (start + consumed xs) := by
  obtain ⟨stop,executed⟩ := attempts_run (trials_trace.mp run).checked time start
  rw [← effects executed]
  exact trials_trace.mpr executed

def compile (library : Library) (now : Number) : List Statement → Code Unit
  | .probe form target _ :: rest =>
    seq (probe (library target.root) form target)
      (seq (expect (!rest.isEmpty)) (trials (library target.root) now rest))
  | _ => .blocked "missing leading isConstructor probe"

variable {library : Library} {msg : Option Text}

theorem compile_iff :
    Runs sys (compile library now (.probe form p msg :: xs)) n () m ↔
      PassedProbe (library p.root) form p ∧ xs ≠ [] ∧ Attempts (library p.root) now xs n m := by
  rw [compile,probe_step,seq_iff]
  constructor
  · rintro ⟨ok,_,needed,rest⟩
    obtain ⟨yes,rfl⟩ := expect_iff.mp needed
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff] at yes
    exact ⟨ok,yes,trials_iff.mp rest⟩
  · rintro ⟨ok,nonempty,rest⟩
    refine ⟨ok,_,expect_iff.mpr ⟨?_,rfl⟩,trials_iff.mpr rest⟩
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff]
    exact nonempty

theorem compile_trace :
    Trace (compile library now (.probe form p msg :: xs)) n () m ↔
      PassedProbe (library p.root) form p ∧ xs ≠ [] ∧ Attempts (library p.root) now xs n m :=
  trace_iff.trans compile_iff

theorem compile_effects (run : Trace (compile library now xs) n () m) : m = n + consumed xs := by
  cases xs with
  | nil => cases trace_iff.mp run
  | cons head tail =>
    cases head with
    | attempt => cases trace_iff.mp run
    | probe => rw [consumed]; exact effects (compile_trace.mp run).2.2

end JsProof.Test262.ConstructorCheck
