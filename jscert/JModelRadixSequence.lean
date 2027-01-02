import JModelRadixCall
import FlowSeries

/-!
Each non-escaping Number wrapper has a private heap. The outer caller
retains the outcomes in reverse chronological order. A conversion outside
the supported cases blocks the statement before any assertion succeeds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixCall
open Test262 Test262.NumberRadix
open Flow.Linear (Code effect sequence machine isolate)
open AsyncMachine (Ends)
variable {call : Observer} {x : Target} {a : Argument} {o : NumberRadix.Outcome}
  {t : Store}

abbrev History := List NumberRadix.Outcome
variable {c : NumberRadix.Command} {h z : History} {p : NumberRadix.Program}

def record (required : NumberRadix.Outcome) (result : NumberRadix.Outcome × Store) :
    Code History Unit :=
  Flow.Linear.insist (decide (result.1 = required))
    (.read fun log => .write (result.1::log) (.done ()))

def statement (call : Observer) (c : NumberRadix.Command) : Code History Unit :=
  (isolate c.target.heap (invoke call c.target c.argument)).bind (record c.expectation.required)

theorem record_iff {r : NumberRadix.Outcome × Store} :
    Ends (record o r) h () z ↔ r.1 = o ∧ r.1::h = z := by
  rw [record,AsyncMachine.checked,decide_eq_true_eq,AsyncMachine.relation,
    Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff,and_iff_right rfl]

theorem statement_iff :
    Ends (statement call c) h () z ↔ c.Fulfilled ∧ c.expectation.required::h = z := by
  rw [statement,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨actual,t⟩,mid,ran,seen⟩
    obtain ⟨tr,rfl⟩ := Flow.Linear.isolate_trace.mp ran
    obtain ⟨same,history⟩ := record_iff.mp seen
    change actual = c.expectation.required at same
    subst actual
    exact ⟨evaluate_iff.mp (invoke_iff.mp tr).1,history⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨(c.expectation.required,c.target.heap),h,
      Flow.Linear.isolate_trace.mpr ⟨invoke_iff.mpr ⟨evaluate_iff.mpr ok,rfl⟩,rfl⟩,
      record_iff.mpr ⟨rfl,rfl⟩⟩

def sequenceLog (h : History) : NumberRadix.Program → History
  | [] => h
  | c::cs => sequenceLog (c.expectation.required::h) cs

def block (call : Observer) := Flow.Series.compile (statement call)

theorem block_iff :
    Ends (block call p) h () z ↔ p.all NumberRadix.Command.check = true ∧ sequenceLog h p = z := by
  induction p generalizing h with
  | nil =>
    rw [AsyncMachine.relation,block,Flow.Series.empty]
    exact ⟨fun eq => ⟨rfl,eq⟩,And.right⟩
  | cons c tail ih =>
    rw [List.all_cons,Bool.and_eq_true,NumberRadix.Command.checked,sequenceLog,
      AsyncMachine.relation,block,Flow.Series.cons]
    constructor
    · rintro ⟨u,first,rest⟩
      obtain ⟨yes,rfl⟩ := statement_iff.mp (AsyncMachine.relation.mpr first)
      obtain ⟨more,eq⟩ := ih.mp (AsyncMachine.relation.mpr rest)
      exact ⟨⟨yes,more⟩,eq⟩
    · rintro ⟨⟨first,tail⟩,eq⟩
      exact ⟨_,AsyncMachine.relation.mp (statement_iff.mpr ⟨first,rfl⟩),
        AsyncMachine.relation.mp (ih.mpr ⟨tail,eq⟩)⟩

def Replayed (p : NumberRadix.Program) :=
  p ≠ [] ∧ ∀ call h, Ends (block call p) h () (sequenceLog h p)

theorem replayed : Verified p ↔ Replayed p := by
  rw [Verified,← all_checked]
  constructor
  · exact fun ok => ⟨ok.1,fun _ _ => block_iff.mpr ⟨ok.2,rfl⟩⟩
  · exact fun ok => ⟨ok.1,(block_iff.mp (ok.2 (fun _ _ _ s => (.typeError,s)) [])).1⟩

end JsProof.JSCert.Registered.RadixCall
