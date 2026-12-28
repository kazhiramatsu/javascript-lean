import Test262IfChoiceInput
import NumberPrecision

/-!
The anonymous call and the uninvoked named expression have distinct effects. A thrown condition preserves its allocated function and call record. Error identities stand for fresh ordinary errors, used only by catch and strict comparison with primitives. A Test262Error is also permanently counted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open Values (Datum Number)
open GeneratorMeta (unpack repack truth strict flag num)

abbrev Scope := Option V
abbrev Action := TryFlow.Action Store V
abbrev Outcome := TryFlow.Outcome Store V

def Expr.eval (scope : Scope) : Expr → TryFlow.Test Store V
  | .literal v,s => some (.ok (.primitive v),s)
  | .construct w x,s => do
    let (v,t) ← box w x s.world
    pure (.ok v,{s with world := t})
  | .closure named call code,s =>
    let (value,t) := function named s.world
    if call then some (code.result,{s with world := t,called := s.called+1})
    else some (.ok value,{s with world := t})
  | .negate e,s => do
    let (result,t) ← e.eval scope s
    match result with
    | .ok v => pure (.ok (flag (!truth v)),t)
    | .error x => pure (.error x,t)
  | .direct source,s => do
    let b ← inner source
    pure (.ok (flag b),{s with evals := (source,b)::s.evals})
  | .countNe n,s => do
    let current ← s.counter
    pure (.ok (flag (!strict (num current) (num n))),s)
  | .caughtNe d,s => do
    let x ← scope
    pure (.ok (flag (!strict x (.primitive d))),s)

theorem truthy_box {scope w x s result t}
    (ok : Expr.eval scope (.construct w x) s = some (result,t)) :
    ∃ value, result = .ok value ∧ truth value = true ∧ t.counter = s.counter := by
  obtain ⟨⟨v,h⟩,hit,eq⟩ := unpack ok
  cases eq
  exact ⟨v,rfl,(fresh_truth hit).1,rfl⟩

theorem closure_not_called (scope : Scope) (s : Store) (named : Bool) (a b : Body) :
    Expr.eval scope (.closure named false a) s = Expr.eval scope (.closure named false b) s ∧
    Expr.eval scope (.closure named false a) s = some (.ok (function named s.world).1,
      {s with world := (function named s.world).2}) := ⟨rfl,rfl⟩

theorem throws (scope : Scope) (s : Store) (named : Bool) (v : Datum) :
    Expr.eval scope (.closure named true (.raise v)) s = some (.error (.primitive v),
      {s with world := (function named s.world).2,called := s.called+1}) := rfl

theorem Expr.safe {scope e s out} (ok : Expr.eval scope e s = some out) :
    s.failed = out.2.failed := by
  induction e generalizing s out with
  | literal => cases ok;rfl
  | construct =>
    obtain ⟨⟨_,_⟩,_,h⟩ := unpack ok
    cases h
    rfl
  | closure named call code => cases call <;> cases ok <;> rfl
  | negate _ ih =>
    obtain ⟨⟨r,u⟩,ev,eq⟩ := unpack ok
    have keep := ih ev
    cases r <;> cases eq <;> exact keep
  | direct | countNe | caughtNe =>
    obtain ⟨_,_,h⟩ := unpack ok
    cases h
    rfl

def asStatement (scope : Scope) (e : Expr) : Action := fun s => do
  let (answer,t) ← e.eval scope s
  match answer with
  | .ok x => pure (.normal (some x),t)
  | .error x => pure (.thrown x,t)

def fault (testFailure : Bool) (s : Store) : Outcome :=
  let (i,t) := s.world.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  (.thrown (.object i),{s with world := t,failed := if testFailure then s.failed+1 else s.failed})

inductive Leaf where
  | empty
  | declare (n : Nat)
  | assign (n : Nat)
  | increment
  | fail
  | unbound
  | expression (e : Expr)
  deriving Lean.ToExpr

def Leaf.act (scope : Scope) : Leaf → Action
  | .empty,s => some (.normal none,s)
  | .declare n,s => some (.normal none,{s with counter := some n})
  | .assign n,s => do
    let _ ← s.counter
    pure (.normal (some (num n)),{s with counter := some n})
  | .increment,s => do
    let n ← s.counter
    guard (decide (n+1 ≤ 2^53))
    pure (.normal (some (num n)),{s with counter := some (n+1)})
  | .fail,s => some (fault true s)
  | .unbound,s => some (fault false s)
  | .expression e,s => asStatement scope e s

theorem incremented {scope s out} (hit : Leaf.act scope .increment s = some out) :
    ∃ n, s.counter = some n ∧ out.1 = .normal (some (num n)) ∧
      out.2.counter = some (n+1) ∧
      (Number.ofNat (n+1)).finiteUnits = some (false,(n+1) * 2^1074) := by
  obtain ⟨n,old,hit⟩ := unpack hit
  obtain ⟨_,ok,eq⟩ := unpack hit
  cases eq
  exact ⟨n,old,rfl,rfl,Number.int_exact (z := .ofNat (n+1))
    (of_decide_eq_true (GeneratorMeta.guarded ok))⟩

end JsProof.Test262.IfChoice
