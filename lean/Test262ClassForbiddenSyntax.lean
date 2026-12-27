import Test262ClassForbiddenLex
import Test262GlobalNames

/-!
A fresh method is installed on one statically identified receiver. Only
one invocation can occur. A generator reaches its entire yield-free body
on the first next request. Every observed global and local name is retained.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

inductive Form where
  | object | expression | declaration
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Receiver where
  | holder | prototype
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Suffix where
  | call | next | nextValue
  deriving Repr, DecidableEq, Lean.ToExpr

structure Method where
  form : Form
  owner : String
  key : String
  isStatic : Bool
  generator : Bool
  directive : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.installed (m : Method) : Receiver :=
  if m.form == .object || m.isStatic then .holder else .prototype

def Method.strict (m : Method) : Bool := m.form != .object || m.directive

structure Call where
  receiver : Receiver
  action : Suffix
  deriving Repr, DecidableEq, Lean.ToExpr

def Call.enters (c : Call) (m : Method) : Bool :=
  c.receiver == m.installed && (m.generator == (c.action != .call))

inductive RestrictedKey where
  | caller | arguments
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Change where
  | leave
  | value (n : Nat)
  | getter (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Setup where
  sentinel : String
  helper : String
  deriving Repr, DecidableEq, Lean.ToExpr

structure Indirect where
  setup : Setup
  descriptor : String
  result : String
  enabled : Bool
  change : Change
  verify : Bool
  expected : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Probe where
  | direct (key : RestrictedKey) (expected : Bool)
  | indirect (body : Indirect)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  counter : String
  initial : Nat
  method : Method
  probe : Probe
  call : Call
  final : Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def Probe.names : Probe → List String
  | .direct .. => []
  | .indirect b => [b.setup.sentinel,b.setup.helper,b.descriptor,b.result]

def bindingsOK : List String → Bool
  | [] => true
  | x::xs => Realm.scriptIdentifier x && !xs.contains x && bindingsOK xs

def Program.scoped (p : Program) : Bool :=
  bindingsOK (p.counter :: p.method.owner :: p.probe.names) &&
  identifier p.method.key &&
  !(["__proto__", "prototype", "constructor", "length", "name", "caller",
    "arguments", "hasOwnProperty"].contains p.method.key) &&
  !(p.method.form == .object && p.method.isStatic) &&
  (match p.probe with
   | .direct .. => true
   | .indirect _ => p.method.strict)

theorem indirect_strict {p : Program} {b : Indirect} (valid : p.scoped = true)
    (probe : p.probe = .indirect b) : p.method.strict = true := by
  rw [Program.scoped,probe,Bool.and_eq_true] at valid
  exact valid.2

theorem fresh_binding {x xs} (ok : bindingsOK (x::xs) = true) :
    Realm.scriptNames.contains x = false ∧ xs.contains x = false ∧ bindingsOK xs = true := by
  rw [bindingsOK,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨Realm.not_global ok.1.1,ok.1.2,ok.2⟩
end JsProof.Test262.Classes.Restricted
