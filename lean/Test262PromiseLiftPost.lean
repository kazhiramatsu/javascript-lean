import Test262PromiseLiftRun

/-!
Each trial agrees with the output at its exact source index. Explicit exception assertions must see that class. A missing exception assertion requires normal completion. All final ledgers are drained and handled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
theorem File.Execution.unique {f : File} {xs ys : List End}
    (left : f.Execution xs) (right : f.Execution ys) : xs = ys :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

def atIndex {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => atIndex xs n

theorem Runs.length {ps os} (run : Runs ps os) : os.length = ps.length := by
  induction run with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem Runs.at_index {ps os} (run : Runs ps os) {p : Trial} {i : Nat}
    (pos : atIndex ps i = some p) :
    ∃ out, atIndex os i = some out ∧ Returned p out ∧ Confirmed p out := by
  induction run generalizing i with
  | nil => cases pos
  | cons ret conf _ ih =>
    cases i with
    | zero => cases pos; exact ⟨_,rfl,ret,conf⟩
    | succ => exact ih pos

theorem Runs.covered {ps os} (run : Runs ps os) {out : End} (mem : out ∈ os) :
    ∃ p ∈ ps, Returned p out ∧ Confirmed p out := by
  induction run with
  | nil => cases mem
  | cons ret conf _ ih =>
    cases mem with
    | head => exact ⟨_,.head _,ret,conf⟩
    | tail _ rest =>
      obtain ⟨p,present,step⟩ := ih rest
      exact ⟨p,.tail _ present,step⟩

theorem Confirmed.no_hidden_throw {p : Trial} {out : End} (h : Confirmed p out)
    (no : p.tests.any Check.raisesError = false) : ∃ v, out.1 = .normal v := by
  have normal := h.observed
  rw [no] at normal
  change (PromiseLift.normal out).isSome = true at normal
  unfold PromiseLift.normal at normal
  cases e : out.1 <;> rw [e] at normal
  · exact ⟨_,rfl⟩
  all_goals cases normal

theorem Confirmed.exception {p : Trial} {out : End} {err : ErrorClass}
    (h : Confirmed p out) (test : Check.raises err ∈ p.tests) :
    failure out = some err := by
  have yes := h.claims _ test
  change (failure out == some err) = true at yes
  cases e : failure out <;> rw [e] at yes
  · cases yes
  rename_i c
  cases c <;> cases err <;> first | rfl | cases yes

structure File.Post (f : File) (outs : List End) : Prop where
  length : outs.length = f.trials.length
  aligned : ∀ i p, atIndex f.trials i = some p →
    ∃ out, atIndex outs i = some out ∧ Confirmed p out ∧
      ∃ h tail, Call p p.initial (out.1,h) ∧ out.2.extra.ledger = h.extra.ledger ∧
        out.2.extra.captures = h.extra.captures ∧ out.2.extra.trace = h.extra.trace ++ tail
  final : ∀ out ∈ outs, out.2.extra.ledger.queue = [] ∧ out.2.extra.ledger.unhandled = []

theorem File.Execution.post {f : File} {outs : List End} (h : f.Execution outs) : f.Post outs := by
  refine ⟨h.steps.length,?_,?_⟩
  · intro i p found
    obtain ⟨out,aligned,ret,ok⟩ := h.steps.at_index found
    exact ⟨out,aligned,ok,ret.final_state⟩
  · intro out mem
    obtain ⟨_,_,_,ok⟩ := h.steps.covered mem
    exact ⟨ok.drained,ok.handled⟩

end JsProof.Test262.PromiseLift
