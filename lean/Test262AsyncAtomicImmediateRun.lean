import Test262AsyncAtomicImmediateReport

/-!
The checker compares the indexed primitive values directly. Its correctness
proof constructs the FIFO execution and exact single success report without
the certificate reducing the promise table for every Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

structure Program where
  env : Environment
  direct : List Probe
  items : List Item
  checks : List Assertion
  deriving Lean.ToExpr, Repr

def Program.total (p : Program) := 1 + (p.direct.map Probe.count).sum + p.checks.length

def Sample.values (sample : Sample) := sample.events.map Observation.value

theorem Gathered.nonempty (ok : Gathered env w xs s) (used : xs.isEmpty = false) :
    s.values.isEmpty = false := by
  cases ok with
  | nil => cases used
  | cons => rfl

def Program.enabled (p : Program) :=
  !p.items.isEmpty && !p.checks.isEmpty && p.direct.all (Probe.accepts p.env)

def run (_strict : Bool) (p : Program) : Option Nat := do
  guard p.enabled
  let sample ← gather p.env 0 p.items
  guard (p.checks.all (Assertion.check sample.values))
  pure p.total

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  items : p.items.isEmpty = false
  tested : p.checks.isEmpty = false
  prior : Good p.env p.direct
  finished : ∃ s out, Gathered p.env 0 p.items s ∧
    perform s.values p.checks = some out ∧ out.reports = [unitResult]
  count : n = p.total

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    cases enabled : p.enabled
    · rw [run,enabled] at ok; cases ok
    have passed := enabled
    rw [Program.enabled,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      Bool.not_eq_true',good_iff] at passed
    obtain ⟨⟨used,checks⟩,good⟩ := passed
    obtain ⟨_,_,rest⟩ := unpack ok
    obtain ⟨sample,got,last⟩ := unpack rest
    have gathered := gather_iff.mp got
    cases all : p.checks.all (Assertion.check sample.values) <;> rw [all] at last
    · cases last
    obtain ⟨out,ran,sent⟩ := perform_total (gathered.nonempty used) p.checks
    cases last
    exact ⟨used,checks,good,⟨sample,out,gathered,ran,sent.once_iff.mpr (verified_iff.mp all)⟩,rfl⟩
  · intro ok
    obtain ⟨s,out,gathered,ran,sent⟩ := ok.finished
    have all := verified_iff.mpr ((delivered ran).once_iff.mp sent)
    rw [run,Program.enabled,ok.items,ok.tested,good_iff.mpr ok.prior,gather_iff.mpr gathered]
    change (guard (p.checks.all (Assertion.check s.values) = true) >>= fun _ => some p.total) = _
    rw [all,ok.count]
    rfl

theorem Runs.effects (ok : Runs strict p n) :
    ∃ s out, Gathered p.env 0 p.items s ∧ Verified s.values p.checks ∧
      perform s.values p.checks = some out ∧ Delivered s.values p.checks out ∧
      out.reports = [unitResult] ∧
      ∀ little, ∃ k, Serial (fmt p.env.layout) (area p.env.layout little)
        (s.events.map Observation.record) zeros k ∧
        (area p.env.layout little).read k = s.last := by
  obtain ⟨s,out,gathered,ran,sent⟩ := ok.finished
  have post := delivered ran
  exact ⟨s,out,gathered,post.once_iff.mp sent,ran,post,sent,
    fun little => gathered.memory little (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)⟩

end JsProof.Test262.AsyncAtomicImmediate
