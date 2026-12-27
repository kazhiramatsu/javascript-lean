import Test262DynamicOptionDispatch

/-!
A sequence of argument effects and a second operand interrupted by throw or a generator return. The counts track executed increments. Source-level variables start at zero and receive at most one increment each. The interrupted operation allocates no promise and emits no request, even if conversion of the first operand would have thrown.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Interrupt
open Values

inductive Exit where
  | error (object : Objects.Value)
  | returned (n : Nat)
  deriving Repr, DecidableEq

structure Store where
  before : Nat := 0
  after : Nat := 0
  fresh : Nat := 0
  calls : List (Text × List (Text × Text)) := []
  deriving Repr, DecidableEq

inductive Result where
  | abrupt (exit : Exit)
  | normal (reply : Action)
  deriving Repr, DecidableEq

-- The second argument has been evaluated at this point. An abrupt
-- completion exits before NewPromiseCapability and ToString.
def continueWith (s : Store) (spec : Specifier) :
    Except Exit Options → Option (Result × Store)
  | .error exit => some (.abrupt exit,s)
  | .ok o => do
    let after := {s with fresh := s.fresh + 1}
    let (reply,_) ← Call.evaluate ⟨spec,o⟩
    let calls := match reply with
      | .reject _ => s.calls
      | .request text attrs => s.calls ++ [(text,attrs)]
    return (.normal reply,{after with calls})

theorem interrupted (s : Store) (spec : Specifier) (exit : Exit) :
    continueWith s spec (.error exit) = some (.abrupt exit,s) := rfl

theorem rejected {s : Store} {spec o reason events}
    (h : Call.evaluate ⟨spec,o⟩ = some (.reject reason,events)) :
    continueWith s spec (.ok o) =
      some (.normal (.reject reason),{s with fresh := s.fresh+1}) := by
  rw [continueWith,h]; rfl

theorem sent {s : Store} {spec o text attrs events}
    (h : Call.evaluate ⟨spec,o⟩ = some (.request text attrs,events)) :
    continueWith s spec (.ok o) =
      some (.normal (.request text attrs),{s with fresh := s.fresh+1, calls := s.calls ++ [(text,attrs)]}) := by
  rw [continueWith,h]; rfl

def sequenceTail (s : Store) (spec : Specifier) (x : Except Exit Options) :
    Option (Result × Store) := do
  let (r,t) ← continueWith s spec x
  match r with
  | .abrupt _ => return (r,t)
  | .normal _ => return (r,{t with after := t.after + 1})

def begin (s : Store) := {s with before := s.before + 1}

inductive Driver where
  | throwCall
  | closing (n : Nat)
  deriving Repr

inductive Step where
  | evaluation (answer : Except Exit Options)
  | suspended (v : Datum)
  deriving Repr

def Driver.start : Driver → Step
  | .throwCall => .evaluation (.error (.error thrown))
  | .closing _ => .suspended .undef

def Driver.resume (d : Driver) : Option (Except Exit Options) :=
  match d.start,d with
  | .evaluation result,.throwCall => some result
  | .suspended .undef,.closing n => some (.error (.returned n))
  | _,_ => none

def Driver.exit : Driver → Exit
  | .throwCall => .error thrown
  | .closing n => .returned n

def Driver.run (s : Store) (spec : Specifier) (d : Driver) := do
  let mid := begin s
  let result ← d.resume
  sequenceTail mid spec result

theorem effect (d : Driver) (s : Store) (spec : Specifier) :
    d.run s spec = some (.abrupt d.exit,begin s) := by cases d <;> rfl

theorem retained (d : Driver) (s : Store) (spec : Specifier) :
    ∃ t, d.run s spec = some (.abrupt d.exit,t) ∧ t.before = s.before + 1 ∧
      t.after = s.after ∧ t.fresh = s.fresh ∧ t.calls = s.calls :=
  ⟨begin s,effect d s spec,rfl,rfl,rfl,rfl⟩

theorem return_overrides (s : Store) (spec : Specifier) (n : Nat) :
    (Driver.closing n).start = .suspended .undef ∧
    (Driver.closing n).run s spec = some (.abrupt (.returned n),begin s) :=
  ⟨rfl,effect _ _ _⟩

theorem throw_before_conversion (s : Store) :
    Driver.throwCall.run s .throwing = some (.abrupt (.error thrown),begin s) := rfl

end JsProof.Test262.DynamicOption.Interrupt
