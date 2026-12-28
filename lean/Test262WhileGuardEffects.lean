import Test262WhileGuardLaws
import Test262AsyncNamedScopeCell
import Test262Assert

/-!
Primitive guards, object literals, named function expressions and one immediate invocation. Guard allocation and call occurrences are distinct observations. An unconditional break in the do body skips the entire guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileGuard
open WhileLoop (Code Order Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open JsProof.Objects.Properties (truthy)

inductive Guard where
  | literal (v : Scalar)
  | object
  | function
  | invoke (result : Scalar)
  deriving Lean.ToExpr

inductive Work where
  | assign (v : Scalar)
  | declare (v : Scalar) (conditional : Bool)
  | typeofName
  deriving Lean.ToExpr

inductive Event where
  | tested | object | create | call | inspect | put (v : Scalar)
  deriving DecidableEq

structure State where
  value : Scalar := .undef
  history : List Event := []

def report (s : State) (e : Event) : State :=
  {s with history := s.history ++ [e]}

def put (s : State) (v : Scalar) : State :=
  ⟨v,s.history ++ [Event.put v]⟩

def Guard.read (g : Guard) : Objects.Value :=
  match g with
  | .literal v | .invoke v => .primitive v.datum
  | .object | .function => .object 0

def Guard.effects (g : Guard) (s : State) : State :=
  let entered := report s .tested
  match g with
  | .literal _ => entered
  | .object => report entered .object
  | .function => report entered .create
  | .invoke _ => report (report entered .create) .call

def test (g : Guard) (s : State) := (Except.ok (ε := ForOf.Fault) g.read,g.effects s)

/-- The name is bound only in the named function expression's private
environment. The surrounding Script has no declaration for it. -/
def visible := AsyncNamedScope.get ([] : AsyncNamedScope.Environment Nat)

theorem private_name (id : Nat) :
    AsyncNamedScope.get (AsyncNamedScope.named .direct id []) = some id ∧ visible = none :=
  ⟨AsyncNamedScope.get_name ..,rfl⟩

def body (w : Work) (s : State) : Exit × State :=
  match w with
  | .assign v => (.normal (some v),put s v)
  | .declare v false => (.stop none none,put s v)
  | .declare v true =>
    (if v.test then .stop none (some .undef) else .normal (some .undef),put s v)
  | .typeofName =>
    let value : Scalar := .num 1
    (.stop none (some value),put (report s .inspect) value)

def code (g : Guard) (w : Work) : Code State := ⟨test g,body w⟩

theorem pre_false (g : Guard) (w : Work) (s : State) (no : truthy g.read = false) :
    Execution .pre (code g w) [] 1 s ⟨.test,.normal (some .undef),g.effects s⟩ :=
  WhileLoop.test_false rfl no

theorem post_false (g : Guard) (v : Scalar) (s : State) (no : truthy g.read = false) :
    Execution .post (code g (.assign v)) [] 1 s
      ⟨.test,.normal (some v),g.effects (put s v)⟩ :=
  WhileLoop.post_test (e := .normal (some v)) rfl rfl rfl no

theorem skip_call (returned : Scalar) (v : Scalar) (s : State) :
    Execution .post (code (.invoke returned) (.declare v false)) [] 0 s
      ⟨.body,.stop none (some .undef),put s v⟩ :=
  WhileLoop.post_exit (e := .stop none none) rfl rfl

theorem called (returned : Scalar) (v : Scalar) (s : State) (yes : returned.test = true) :
    Execution .pre (code (.invoke returned) (.declare v false)) [] 1 s
      ⟨.body,.stop none (some .undef),put ((Guard.invoke returned).effects s) v⟩ :=
  (WhileLoop.shifted (a := Guard.read (.invoke returned)) rfl yes).mpr (skip_call _ _ _)

theorem hidden (s : State) :
    Execution .pre (code .function .typeofName) [] 1 s
      ⟨.body,.stop none (some (.num 1)),put (report (Guard.function.effects s) .inspect) (.num 1)⟩ ∧
    Execution .post (code .function .typeofName) [] 0 s
      ⟨.body,.stop none (some (.num 1)),put (report s .inspect) (.num 1)⟩ :=
  ⟨(WhileLoop.shifted (a := .object 0) rfl rfl).mpr
      (WhileLoop.post_exit (e := .stop none (some (.num 1))) rfl rfl),
    WhileLoop.post_exit (e := .stop none (some (.num 1))) rfl rfl⟩

end JsProof.Test262.WhileGuard
