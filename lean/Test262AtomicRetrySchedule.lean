import Test262AtomicRetryRun

/-!
Examples for every pair of retry counts as well as simultaneous registration in either order. The open-ended starvation control still produces a concrete empty queue and observes only zero results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

theorem many (zero : Move m p .miss p) (rest : Steps m p cs q) (n : Nat) :
    Steps m p (List.replicate n .miss ++ cs) q := by
  induction n with
  | zero => exact rest
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons zero ih

/-- An execution in which each waiter is delayed just long enough to
observe the requested number of zero results. -/
def stagger (x : Agent) (i j : Nat) : List Command :=
  List.replicate i .miss ++ [.park x,.wake x] ++
  List.replicate j .miss ++ [.park x.other,.wake x.other]

theorem staggered (valid : m = .shared ∨ x = .b) (i j : Nat) :
    Steps m .empty (stagger x i j) (.done x) := by
  have first : Move m (.single x) (.wake x) (.sent x false) :=
    .wake (by rw [Pool.grant,ite_eq_left valid])
  have second : Move m (.sent x true) (.wake x.other) (.done x) :=
    .wake (by rw [Pool.grant,ite_eq_left valid])
  have pause : Move m (.sent x false) .miss (.sent x false) := .miss rfl rfl
  have tail : Steps m (.sent x false) [.park x.other,.wake x.other] (.done x) :=
    .cons (.park (by cases x <;> rfl)) (.cons second .nil)
  rw [stagger,List.append_assoc,List.append_assoc]
  exact many (.miss rfl rfl) (.cons (.park rfl) (.cons first (many pause tail j))) i

theorem together (m : Mode) (x : Agent) :
    let y := if m = .shared then x else .b
    Steps m .empty [.park x,.park x.other,.wake y,.wake y.other] (.done y) := by
  have both : Move m (.single x) (.park x.other) (.pair x) := .park (by cases x <;> rfl)
  cases m <;> cases x <;>
    exact .cons (.park rfl) (.cons both (.cons (.wake rfl) (.cons (.wake rfl) .nil)))

/-- No give-up counter is introduced. A parent that stalls forever before the
first registration can realize every finite all-miss observation. -/
theorem infinite_misses (m : Mode) (n : Nat) :
    ∃ t, Actual m 0 fresh (List.replicate n .miss) t ∧ Frame fresh m .empty t :=
  (starved m n).1.actual (initial (fun _ => rfl))

theorem Runs.completeTrace (ok : Runs strict p n) (pair : p.client = .pair m)
    (steps : Steps m .empty commands (.done first)) :
    Drained m commands first p.checks := by
  rw [ok.complete,pair]
  exact drained steps

theorem Runs.existsTrace (ok : Runs strict p n) (pair : p.client = .pair m)
    (i j : Nat) (valid : m = .shared ∨ x = .b) :
    Drained m (stagger x i j) x p.checks :=
  ok.completeTrace pair (staggered valid i j)

end JsProof.Test262.AtomicRetry
