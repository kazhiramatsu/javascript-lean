import Test262IfChoiceExpr

/-!
The function expression's binding is local and explicit invocation is required to run its code. Sequence and protected execution compose with the same stateful conditional. A caught harness failure cannot be forgotten by any surrounding statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IfChoice
open GeneratorMeta (unpack repack truth)
open TryFlow (restore condition condition_iff)

abbrev Code := Scope → Action

def sequence (a b : Code) : Code := fun scope s => do
  let (r,t) ← a scope s
  match r with
  | .normal none => b scope t
  | .normal (some v) => pure (restore v (← b scope t))
  | other => pure (other,t)

def enter (s : Store) := {s with tested := s.tested+1}

def branch (e : Expr) (a b : Code) : Code := fun scope s =>
  condition .undef truth (e.eval scope) (a scope) (b scope) (enter s)

def catcher (b : Code) : TryFlow.Handler Store V := fun x s =>
  b (some x) {s with caught := x::s.caught}

def attempt (a b : Code) : Code := fun scope s =>
  TryFlow.run .undef (a scope) (some (catcher b)) none s

inductive Stmt where
  | simple (a : Leaf)
  | seq (a b : Stmt)
  | branch (test : Expr) (yes no : Stmt)
  | attempt (body handler : Stmt)
  deriving Lean.ToExpr

def compile : Stmt → Code
  | .simple a => fun scope => a.act scope
  | .seq a b => sequence (compile a) (compile b)
  | .branch test a b => branch test (compile a) (compile b)
  | .attempt a b => attempt (compile a) (compile b)

theorem branch_iff :
    branch e a b scope s = some out ↔
      TryFlow.Conditional .undef truth (e.eval scope) (a scope) (b scope) (enter s) out :=
  condition_iff

theorem attempt_iff :
    attempt a b scope s = some out ↔
      TryFlow.Execution .undef (a scope) (some (catcher b)) none s out :=
  TryFlow.run_iff

theorem test_aborts (scope : Scope) (n : Bool) (v : Values.Datum)
    (a b : Code) (s : Store) :
    branch (.closure n true (.raise v)) a b scope s =
      some (.thrown (.primitive v),{enter s with
        world := (function n s.world).2, called := s.called+1}) :=
  TryFlow.condition_failed (throws scope (enter s) n v)

theorem try_condition {e a b c scope s x t out}
    (threw : Expr.eval scope e (enter s) = some (.error x,t)) :
    attempt (branch e a b) c scope s = some out ↔
    ∃ u, c (some x) {t with caught := x::t.caught} = some u ∧ restore .undef u = out :=
  attempt_iff.trans (TryFlow.caught_iff (TryFlow.condition_failed threw))

theorem skip (a b : Code) (scope : Scope) (s t : Store) (x : V)
    (threw : a scope s = some (.thrown x,t)) :
    sequence a b scope s = some (.thrown x,t) := by
  unfold sequence
  rw [threw]
  rfl

def Safe (a : Code) : Prop := ∀ scope s out, a scope s = some out → s.failed ≤ out.2.failed

theorem leaf_safe (a : Leaf) : Safe (fun scope => a.act scope) := by
  intro scope s out hit
  cases a with
  | empty | declare | unbound => cases hit;exact Nat.le_refl _
  | fail => cases hit;exact Nat.le_succ _
  | assign =>
    obtain ⟨_,_,eq⟩ := unpack hit
    cases eq
    exact Nat.le_refl _
  | increment =>
    obtain ⟨_,_,ok⟩ := unpack hit
    obtain ⟨_,_,eq⟩ := unpack ok
    cases eq
    exact Nat.le_refl _
  | expression =>
    obtain ⟨⟨r,t⟩,ev,eq⟩ := unpack hit
    have same := Expr.safe ev
    cases r <;> cases eq <;> exact Nat.le_of_eq same

theorem sequence_safe {a b} (left : Safe a) (right : Safe b) :
    Safe (sequence a b) := by
  intro scope s out hit
  obtain ⟨⟨r,t⟩,first,rest⟩ := unpack hit
  have bound := left _ _ _ first
  cases r with
  | normal slot =>
    cases slot with
    | none => exact Nat.le_trans bound (right _ _ _ rest)
    | some =>
      obtain ⟨u,second,eq⟩ := unpack rest
      cases eq
      exact Nat.le_trans bound (right _ _ u second)
  | _ => cases rest;exact bound

theorem branch_safe {a b} (left : Safe a) (right : Safe b) (e : Expr) :
    Safe (branch e a b) := by
  intro scope s out hit
  cases branch_iff.mp hit with
  | failed first => exact Nat.le_of_eq (Expr.safe first)
  | left first _ ran =>
    have bound := left _ _ _ ran
    have same := Expr.safe first
    exact Nat.le_trans (Nat.le_of_eq same) bound
  | right first _ ran =>
    have bound := right _ _ _ ran
    have same := Expr.safe first
    exact Nat.le_trans (Nat.le_of_eq same) bound

theorem attempt_safe {a b} (left : Safe a) (right : Safe b) :
    Safe (attempt a b) := by
  intro scope s out hit
  obtain ⟨r,t,first,next,done⟩ := attempt_iff.mp hit
  have bound := left _ _ _ first
  cases done
  cases next with
  | bypass => exact bound
  | caught _ ran =>
    have second := right _ _ _ ran
    exact Nat.le_trans bound second

theorem safe (p : Stmt) : Safe (compile p) := by
  induction p with
  | simple a => exact leaf_safe a
  | seq _ _ a b => exact sequence_safe a b
  | branch _ _ _ a b => exact branch_safe a b _
  | attempt _ _ a b => exact attempt_safe a b

end JsProof.Test262.IfChoice
