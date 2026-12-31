import Test262FunctionProtoFieldsRealm

/-! Get either searches both prototype levels or invokes a restricted getter with Function.prototype as receiver and no arguments. The comparison never observes the accessor identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProtoFields
open Objects
open Values (Datum Text)
open ThrowType (ascii)
open ThrowType (Name Side Accessors Invocation Store invoke proto)

inductive Absent where
  | callee
  | prototype
  | length
  deriving Lean.ToExpr

def Absent.key : Absent → Key
  | .callee => FunctionProtoFields.key "callee"
  | .prototype => FunctionProtoFields.prototype
  | .length => lengthKey

def Admitted (a : Accessors) : Prop :=
  ∀ k, ThrowType.callable (a k .getter) = true

theorem baseline : Admitted (ThrowType.standard ThrowType.thrower) := fun _ => rfl
theorem separated : Admitted ThrowType.splitLayout := by intro k; cases k <;> rfl

theorem missing (a : Accessors) (events : List Invocation) (k : Absent) :
    Get invoke (after a events) proto k.key (.object proto) 2 (.normal .undef,after a events) := by
  cases k <;> exact get_iff.mpr rfl

def record (a : Accessors) (k : Name) : Invocation :=
  ⟨a k .getter,.object proto,[]⟩

theorem restricted_error {a} (valid : Admitted a) (events : List Invocation) (k : Name) :
    ThrowType.Raises (after a events) k none (after a (record a k::events)) :=
  .read (ThrowType.getter (erased a events).1
    (ThrowType.installed {prototype:=some parent} a k) (valid k))

inductive Observation where
  | absent (k : Absent) (expected : Datum)
  | throws (k : Name)
  deriving Lean.ToExpr

def Observation.check : Observation → Bool
  | .absent _ want => Harness.accepts (some true) .undef want
  | .throws _ => true

def log (a : Accessors) : List Invocation → List Observation → List Invocation
  | events,[] => events
  | events,.absent _ _::rest => log a events rest
  | events,.throws k::rest => log a (record a k::events) rest

inductive Trace : Store → List Observation → Store → Prop where
  | done : Trace h [] h
  | absent {k : Absent} : Resolves h →
      Get invoke h proto k.key (.object proto) 2 (.normal .undef,h) →
      Harness.Returns (some true) .undef want → Trace h rest t →
      Trace h (.absent k want::rest) t
  | throws : Resolves h → ThrowType.Raises h k none m → Trace m rest t →
      Trace h (.throws k::rest) t

theorem traced {a} (valid : Admitted a) {xs : List Observation}
    (ok : xs.all Observation.check = true) (events : List Invocation) :
    Trace (after a events) xs (after a (log a events xs)) := by
  induction xs generalizing events with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases x with
    | absent k want =>
      exact .absent (resolves a events).2 (missing a events k)
        ((Harness.accepts_iff _ _ _).mp first) (ih tail _)
    | throws k => exact .throws (resolves a events).2 (restricted_error valid events k) (ih tail _)

end JsProof.Test262.FunctionProtoFields
