import Test262AsyncForbiddenRestricted
import Test262FunctionForbiddenParse
import NumberPrecision

/-!
The inner name of a named expression can coincide with its outer binding.
Both denote the same function during the one call. A distinct inner name
must not capture a helper, an assertion, the counter, or a local. Calls
through a method use its actual holder and .next matches generator kind.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Values
open Classes.Restricted (Method Probe Own Receiver bindingsOK RestrictedKey
  alternative alternative_allowed)

abbrev Tokens := Classes.Restricted.Tokens
abbrev lexAll := Classes.Restricted.lexAll

inductive Form where
  | arrow
  | declaration
  | expression (assignment : Bool) (innerName : Option String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Target where
  | free (binding : String) (form : Form) (generator directive : Bool)
  | method (info : Method)
  deriving Repr, DecidableEq, Lean.ToExpr

def Target.outer : Target → String
  | .free binding .. => binding
  | .method m => m.owner

def Target.display : Target → String
  | .free _ (.expression _ (some name)) .. => name
  | .free binding .. => binding
  | .method m => m.key

def Target.generator : Target → Bool
  | .free _ _ gen _ => gen
  | .method m => m.generator

def Target.receiver : Target → Option Receiver
  | .free .. => none
  | .method m => some m.installed

def Target.strict : Target → Bool
  | .free _ _ _ directive => directive
  | .method m => m.strict

def Target.shape (locals : List String) : Target → Bool
  | .free _ .arrow generator _ => !generator
  | .free _ (.expression _ (some name)) _ _ =>
    Realm.scriptIdentifier name && !locals.contains name
  | .free .. => true
  | .method m =>
    identifier m.key &&
    !(["__proto__", "prototype", "constructor", "length", "name", "caller",
      "arguments", "hasOwnProperty"].contains m.key) &&
    !(m.form == .object && m.isStatic)

structure Invocation where
  receiver : Option Receiver
  next : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  counter : String
  initial : Nat
  target : Target
  probe : Probe
  call : Invocation
  final : Nat
  deriving Repr, Lean.ToExpr

def Program.scoped (p : Program) : Bool :=
  bindingsOK (p.target.outer :: p.counter :: p.probe.names) &&
  p.target.shape (p.counter :: p.probe.names) &&
  match p.probe with
  | .direct .. => true
  | .indirect _ => p.target.strict

def Program.enters (p : Program) : Bool :=
  decide (p.call.receiver = p.target.receiver) && decide (p.call.next = p.target.generator)

def Program.safe (p : Program) : Bool :=
  p.scoped && p.enters && decide (p.initial < 9007199254740991 ∧ p.final ≤ 2^53)

def Program.check (p : Program) : Bool :=
  p.safe && p.probe.check && decide (p.initial+1 = p.final)

def Program.observation (p : Program) (h : Own) :=
  observe p.target.generator p.target.display h p.probe

def Program.Allowed (p : Program) (strict : Bool) (h : Own) : Prop :=
  h.Allowed strict (strict || p.target.strict)

structure Verified (p : Program) (h : Own) : Prop where
  scope : p.scoped = true
  select : p.call.receiver = p.target.receiver
  resume : p.call.next = p.target.generator
  exactRange : p.initial < 9007199254740991
  body : (p.observation h).good
  count : p.initial+1 = p.final

variable {p : Program} {h : Own} {strict : Bool}

theorem indirect_strict (ok : p.scoped = true) {b} (kind : p.probe = .indirect b) :
    p.target.strict = true := by
  rw [Program.scoped,kind,Bool.and_eq_true] at ok
  exact ok.2

theorem verified (ok : p.check = true) (allowed : p.Allowed strict h) : Verified p h := by
  rw [Program.check,Program.safe,Program.enters,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨scope,⟨sel,inv⟩⟩,small⟩,probe⟩,count⟩ := ok
  refine ⟨scope,of_decide_eq_true sel,of_decide_eq_true inv,(of_decide_eq_true small).1,
    ?_,of_decide_eq_true count⟩
  cases kind : p.probe with
  | direct k b =>
    rw [kind,Probe.check,Bool.not_eq_true'] at probe
    rw [Program.observation,kind,observe,Observation.good,absent,probe]
  | indirect b =>
    rw [kind,Probe.check] at probe
    have active : (strict || p.target.strict) = true := by
      rw [indirect_strict scope kind,Bool.or_true]
    rw [Program.observation,kind,observe,Observation.good]
    exact Classes.Restricted.Indirect.correct probe h (allowed.2 active)

theorem Verified.detect (r : Verified p alternative) : p.check = true := by
  rw [Program.check,Program.safe,Program.enters,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨⟨r.scope,⟨decide_eq_true r.select,decide_eq_true r.resume⟩⟩,
    decide_eq_true ⟨r.exactRange,by rw [← r.count]; exact Nat.le_trans r.exactRange (by decide : 9007199254740991 ≤ 2^53)⟩⟩,?_⟩,decide_eq_true r.count⟩
  have body := r.body
  cases kind : p.probe with
  | direct key expected =>
    rw [Program.observation,kind,observe,Observation.good,absent] at body
    subst expected
    rfl
  | indirect b =>
    rw [Program.observation,kind,observe,Observation.good] at body
    exact Classes.Restricted.Indirect.detect body

theorem uniform_iff (p : Program) :
    p.check = true ↔ ∀ h, p.Allowed false h → Verified p h :=
  ⟨fun ok _ allowed => verified ok allowed,
    fun all => (all alternative (alternative_allowed _)).detect⟩

theorem Verified.number (r : Verified p h) :
    (Number.ofNat p.initial).finiteUnits = some (false,p.initial * 2^1074) ∧
    (Number.ofNat p.final).finiteUnits = some (false,(p.initial+1) * 2^1074) := by
  have bound : p.initial+1 ≤ 2^53 :=
    Nat.le_trans r.exactRange (by decide : 9007199254740991 ≤ 2^53)
  rw [← r.count]
  exact ⟨Number.natural_exact (Nat.le_trans (Nat.le_succ _) bound),
    Number.natural_exact bound⟩

end JsProof.Test262.AsyncForbidden
