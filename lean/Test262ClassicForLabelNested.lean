import Test262ClassicForLabelTarget

/-!
The inner bound depends on the outer index. Its execution
preserves that index in all exit paths, including continue outer and
break outer. Every nested body result has a genuine inner execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

theorem falls {limit current : Nat} (positive : 0 < limit-current) :
    limit-(current+1)+1 = limit-current := by
  rw [Nat.sub_succ]
  exact Nat.sub_add_cancel positive

theorem entry_unchanged (how cut target s) :
    (pairStep how cut target s).2.i = s.i ∧ (pairStep how cut target s).2.j = s.j := by
  rw [pairStep]
  cases takePair how cut s.i s.j <;> exact ⟨rfl,rfl⟩

theorem row_falling (how cut t) : Falling (inner how cut t) := by
  intro s active _
  let next := (pairStep how cut t s).2
  change next.i+1-(next.j + 1)+1 = s.i+1-s.j
  obtain ⟨i,j⟩ := entry_unchanged how cut t s
  change next.i = s.i at i
  change next.j = s.j at j
  rw [i,j]
  exact falls active

theorem row_preserves (how cut t) : Preserves (inner how cut t) State.i :=
  ⟨fun _ => rfl,fun s => (entry_unchanged how cut t s).1,fun _ => rfl⟩

theorem row_execution (how cut t s) :
    ∃ n r, n ≤ s.i+2 ∧ Execution (inner how cut t).machine ["nested"] n s r ∧
      row how cut t s = (discharge (some "nested") r.exit,r.state) ∧ r.state.i = s.i :=
  ⟨_,_,rank_limit (row_falling how cut t) s,execution (row_falling how cut t) s,
    rfl,(row_preserves how cut t).run s⟩

inductive Layout where
  | single
  | pairs (t : Target)
  deriving Lean.ToExpr, DecidableEq

def outer (how : Transfer) (cut limit : Nat) (layout : Layout) : Counter State :=
  ⟨fun s => {s with i := 0},fun s => limit-s.i,
    match layout with
    | .single => singleStep how cut
    | .pairs t => row how cut t,
    State.outerNext,match layout with | .single => [] | .pairs _ => ["outer"]⟩

theorem outer_preserves (how cut limit layout s) :
    ((outer how cut limit layout).body s).2.i = s.i := by
  cases layout with
  | single =>
    change (singleStep how cut s).2.i = _
    rw [singleStep]
    cases takeSingle how cut s.i <;> rfl
  | pairs t => exact (row_preserves how cut t).run s

theorem outer_falling (how cut limit layout) : Falling (outer how cut limit layout) := by
  intro s active _
  change limit-(((outer how cut limit layout).body s).2.i+1)+1 = limit-s.i
  rw [outer_preserves]
  exact falls active

def report (a : Span State) : Exit × State :=
  (discharge (some "outer") a.final.exit,a.final.state)

def perform (how : Transfer) (cut limit : Nat) (layout : Layout) (s : State) :=
  report ((outer how cut limit layout).run s.reset)

theorem outer_execution (how cut limit layout s) :
    let c := outer how cut limit layout
    ∃ n r, n ≤ limit+1 ∧ Execution c.machine c.labels n s.reset r ∧
      perform how cut limit layout s = (discharge (some "outer") r.exit,r.state) :=
  ⟨_,_,rank_limit (outer_falling how cut limit layout) s.reset,
    execution (outer_falling how cut limit layout) s.reset,rfl⟩

end JsProof.Test262.ClassicForLabel
