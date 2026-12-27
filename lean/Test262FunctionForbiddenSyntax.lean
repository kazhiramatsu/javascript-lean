import Test262ClassForbiddenFacts

/-!
Single synchronous function, declaration or assignment. Ordinary functions
must be explicitly strict. Arrows and generators also exclude own caller
and arguments in non-strict code. Every indirect query requires strictness.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
abbrev Tokens := Classes.Restricted.Tokens
abbrev lexAll := Classes.Restricted.lexAll

inductive Shape where
  | ordinary | arrow | generator
  deriving Repr, DecidableEq, Lean.ToExpr

structure Binding where
  name : String
  shape : Shape
  declaration : Bool
  directive : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Binding.restricted (f : Binding) : Bool :=
  match f.shape with
  | .ordinary => f.directive
  | .arrow => !f.declaration
  | .generator => true

structure Program where
  counter : String
  initial : Nat
  binding : Binding
  probe : Probe
  suffix : Suffix
  final : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.scoped (p : Program) : Bool :=
  bindingsOK (p.counter :: p.binding.name :: p.probe.names) &&
  p.binding.restricted &&
  match p.probe with
  | .direct .. => true
  | .indirect _ => p.binding.directive

theorem Program.restricted {p : Program} (ok : p.scoped = true) :
    p.binding.restricted = true := by
  rw [Program.scoped,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.2

theorem ordinary_strict {p : Program} (ok : p.scoped = true)
    (regular : p.binding.shape = .ordinary) : p.binding.directive = true := by
  have restriction := Program.restricted ok
  rw [Binding.restricted,regular] at restriction
  exact restriction

theorem indirect_strict {p : Program} (ok : p.scoped = true) {b : Indirect}
    (query : p.probe = .indirect b) : p.binding.directive = true := by
  rw [Program.scoped,query,Bool.and_eq_true] at ok
  exact ok.2
end JsProof.Test262.FunctionRestricted
