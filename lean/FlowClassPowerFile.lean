import FlowClassPowerAction
import FlowClassPowerInstall
import FlowSeries
import Test262ComputedPower

/-! A separate execution is required for every fixed policy. The static
    result constraint is retained independently from the heap semantics. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedPower.PowerFlow
open Values (Number Text Datum)
open Objects (Object Descriptor Key)
open Flow (Runs)
open Flow.OrdinaryAccess
open Flow.Effect (Implements)

variable {p : Program} {ops : Policy} {h t : Store}

def tests (p : Program) := Flow.Series.compile (probe p.expression)

theorem tests_iff {xs} :
    Runs (machine p.layout ops) (tests p xs) h () t ↔ Completes p ops h xs t := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro ran; cases ran; exact .done
    · intro finished; cases finished; exact .done
  | cons a xs ih =>
    rw [tests,Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      exact .step (probe_iff.mp one) (ih.mp tail)
    · intro finished
      cases finished with
      | step one tail => exact ⟨_,probe_iff.mpr one,ih.mpr tail⟩

def Eval (l : Layout) (ops : Policy) (c : Code Unit) (h t : Store) :=
  Flow.VM.Trace (expand l ops) (Flow.VM.start c h) (Flow.VM.start (.done ()) t)

theorem append_tests {xs ys} : Eval p.layout ops (tests p (xs ++ ys)) h t ↔
    ∃ mid, Eval p.layout ops (tests p xs) h mid ∧ Eval p.layout ops (tests p ys) mid t :=
  Flow.Series.trace_append

def compile (p : Program) : Code Unit :=
  (construct p.layout p.expression).bind fun _ => tests p p.statements

def Execution (p : Program) (ops : Policy) (t : Store) :=
  Eval p.layout ops (compile p) empty t

theorem execution_iff : Execution p ops t ↔
    Completes p ops (initialized p.layout (p.expression.key ops)) p.statements t := by
  rw [Execution,Eval,Flow.VM.execution_iff,compile,known (initialized_run ..)]
  exact tests_iff

theorem unique (left : Execution p ops h) (right : Execution p ops t) : h = t :=
  ((Flow.VM.execution_iff.mp left).deterministic (Flow.VM.execution_iff.mp right)).2

def Valid (p : Program) :=
  (∀ a ∈ p.statements, p.layout.result a = some a.expected) ∧
  ∀ ops, Execution p ops (initialized p.layout (p.expression.key ops))

theorem valid_iff : Valid p ↔ Effects p :=
  ⟨fun ok => ⟨ok.1,fun ops => execution_iff.mp (ok.2 ops)⟩,
   fun ok => ⟨ok.1,fun ops => execution_iff.mpr (ok.2 ops)⟩⟩

theorem checked_iff {ts} (parsed : parse ts = some p) : check p = true ↔ Valid p :=
  (check_iff parsed).trans valid_iff.symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Valid p

theorem pass_iff {caller src} : Pass caller src ↔ ComputedPower.Pass caller src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,valid_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,effects⟩
    exact ⟨_,_,lexed,parsed,valid_iff.mpr effects⟩

end JsProof.Test262.ComputedPower.PowerFlow
