import Test262ForOfAbrupt

/-!
A completed BreakableStatement consumes only its own unlabeled
break. A surrounding label, function or assertion handles its own
transfer separately. Ordinary fall-through still evaluates the trailing
throw in every wrapper that has one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
inductive Scope where
  | direct
  | labelled (flag : Bool) (trailing : Fault)
  | invoke (trailing : Fault) (expected : Nat)
  | expectThrow (trailing : Fault)
  deriving DecidableEq, Lean.ToExpr

structure Loop where
  code : Source
  scope : Scope
  region : Region
  expected : Nat
  deriving DecidableEq, Lean.ToExpr

abbrev LoopResult := Final (Client Counters)

def Loop.eval (p : Loop) : Option LoopResult :=
  run p.region.body p.code {}

def returned (n : Nat) : Exit → Bool
  | .leave (.num v) => sameNat v n
  | _ => false

def custom : Exit → Bool
  | .raised .custom => true
  | _ => false

/-- The outer loop is either while (true) with a break exit, or a
one-round while (loop) whose flag is cleared before the for-of. -/
def leavesOuter (flag : Bool) : Exit → Bool
  | .stop (some name) _ => decide (name = "outer")
  | .next (some name) _ => flag && decide (name = "outer")
  | _ => false

def Scope.satisfied (scope : Scope) (transfer : Exit) : Bool :=
  let loop := transfer.finish
  match scope with
  | .direct => match loop with
    | .normal _ => true
    | _ => false
  | .labelled flag poison => leavesOuter flag (followed loop (.raised poison))
  | .invoke poison n => returned n (followed loop (.raised poison))
  | .expectThrow poison => custom (followed loop (.raised poison))

def Loop.valid (p : Loop) (r : LoopResult) : Bool :=
  p.scope.satisfied r.exit && sameNat r.state.localState.i p.expected

theorem Loop.observations {p r} (valid : Loop.valid p r = true) :
    p.scope.satisfied r.exit = true ∧
    (Completions.Scalar.num r.state.localState.i).datum =
      (Completions.Scalar.num p.expected).datum := by
  rw [Loop.valid,Bool.and_eq_true] at valid
  exact ⟨valid.1,numeric valid.2⟩

theorem Loop.execution {p : Loop} {r} (ran : p.eval = some r) :
    ∃ n, n ≤ p.code.values.length + 1 ∧
      Execution (generator p.region.body) [] n .undef ⟨.start p.code,{}⟩ r :=
  sound ran

theorem Loop.observed_close {p : Loop} {r pending}
    (ran : p.eval = some r) (closed : r.why = .closed pending) :
    r.exit = pending ∧ r.state.generator.stage = .completed ∧
    r.state.generator.pull = (.done,r.state.generator) := by
  obtain ⟨_,_,executed⟩ := Loop.execution ran
  exact generator_closed executed closed

theorem next_outer (s : Counters) (g : Cursor) (v prior poison) :
    let region := Region.direct (.count (.next (some "outer") none) poison)
    let m := generator region.body
    let state := Client.mk g s
    let t := (s.put v).bump
    let e := Exit.next (some "outer") (some (.num s.i))
    region.body v g state.localState = (e,t) ∧
      m.after [] prior e ⟨g,t⟩ = .halt ⟨.closed e,e,⟨g.close,t⟩⟩ ∧
      leavesOuter true e = true := ⟨rfl,rfl,rfl⟩

theorem next_inner (s : Counters) (g : Cursor) (v prior poison) :
    let region := Region.direct (.count (.next none none) poison)
    let m := generator region.body
    let t := (s.put v).bump
    let e := Exit.next none (some (.num s.i))
    region.body v g s = (e,t) ∧
      m.after [] prior e ⟨g,t⟩ = .more (.num s.i) ⟨g,t⟩ := ⟨rfl,rfl⟩

end JsProof.Test262.ForOf
