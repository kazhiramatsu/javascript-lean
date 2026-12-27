import Test262NumberFormatRender
import ObjectArraySearchWindow

/-!
Receiver check, argument conversion, finite check and bounds. The
conversion is a suspended observation of ToNumber, not evaluation of
the argument expression. The caller must evaluate that expression first.
A missing conversion result means that the profile cannot model it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values
open Values.Binary64 NumberText
set_option exponentiation.threshold 4096
open Objects.ArraySearch (Offset truncate)

inductive Method where
  | toFixed | toPrecision | toExponential | toString
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Fault where
  | typeError | rangeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Argument where
  | omitted
  | supplied (toNumber : Option (Except Fault Number))

abbrev Plan := Except Fault Mode
abbrev Reply := Except Fault Text

def Method.defaultMode : Method → Mode
  | .toFixed => .fixed 0
  | .toExponential => .shortest true
  | _ => .shortest false

def bounded (method : Method) : Offset → Plan
  | .natural n =>
    if n ≤ 100 then
      match method with
      | .toFixed => .ok (.fixed n)
      | .toExponential => .ok (.precise true n)
      | .toPrecision =>
        if n = 0 then .error .rangeError else .ok (.precise false (n-1))
      | .toString => .error .rangeError
    else .error .rangeError
  | _ => .error .rangeError

def after (method : Method) (x : Number) (k : Offset) : Plan :=
  if method = .toFixed ∨ x.isFinite = true then bounded method k
  else .ok method.defaultMode

def plan (method : Method) (receiver : Option Number) (arg : Argument) : Option Plan :=
  match receiver,arg with
  | none,_ => some (.error .typeError)
  | some _,.omitted => some (.ok method.defaultMode)
  | some x,.supplied y =>
    if method = .toString then none
    else match y with
      | none => none
      | some (.error e) => some (.error e)
      | some (.ok n) => some (after method x (truncate n))

inductive Planned (method : Method) : Option Number → Argument → Plan → Prop where
  | receiver : Planned method none arg (.error .typeError)
  | omitted : Planned method (some x) .omitted (.ok method.defaultMode)
  | abrupt : method ≠ .toString →
      Planned method (some x) (.supplied (some (.error e))) (.error e)
  | special : method ≠ .toString → method ≠ .toFixed → x.isFinite = false →
      Planned method (some x) (.supplied (some (.ok y))) (.ok method.defaultMode)
  | converted : method ≠ .toString → (method = .toFixed ∨ x.isFinite = true) →
      Planned method (some x) (.supplied (some (.ok y))) (bounded method (truncate y))

def finish (receiver : Option Number) : Plan → Option Reply
  | .error e => some (.error e)
  | .ok k =>
    match receiver with
    | none => none
    | some x => (render k x).map Except.ok

def invoke (method : Method) (receiver : Option Number) (arg : Argument) : Option Reply :=
  (plan method receiver arg).bind (finish receiver)

inductive Executes (method : Method) : Option Number → Argument → Reply → Prop where
  | abrupt : Planned method receiver arg (.error e) →
      Executes method receiver arg (.error e)
  | normal : Planned method (some x) arg (.ok k) → k.Valid →
      render k x = some s → Spells k s x →
      Executes method (some x) arg (.ok s)

variable {method : Method} {receiver : Option Number} {arg : Argument} {k : Mode}
  {out : Reply} {result : Plan} {i : Offset} {x : Number}

theorem default_valid (method : Method) : method.defaultMode.Valid := by
  cases method <;> simp only [Method.defaultMode,Mode.Valid,Nat.zero_le]

theorem bounded_valid (ok : bounded method i = .ok k) : k.Valid := by
  cases i with
  | natural n =>
    unfold bounded at ok
    dsimp only at ok
    split at ok
    next small =>
      cases method with
      | toFixed | toExponential => cases ok;exact small
      | toString => cases ok
      | toPrecision =>
        dsimp only at ok
        split at ok
        · cases ok
        cases ok
        exact Nat.le_trans (Nat.sub_le n 1) small
    cases ok
  | _ => cases ok

theorem plan_iff : plan method receiver arg = some result ↔ Planned method receiver arg result := by
  constructor
  · intro ok
    cases receiver with
    | none => cases ok;exact .receiver
    | some x =>
      cases arg with
      | omitted => cases ok;exact .omitted
      | supplied y =>
        unfold plan at ok
        dsimp only at ok
        split at ok
        · cases ok
        next other =>
          cases y with
          | none => cases ok
          | some result =>
            cases result with
            | error e => cases ok;exact .abrupt other
            | ok n =>
              cases ok
              unfold after
              split
              next range => exact .converted other range
              next bypass =>
                have nf : x.isFinite = false := Bool.eq_false_iff.mpr (fun hit => bypass (.inr hit))
                exact .special other (fun hit => bypass (.inl hit)) nf
  · intro ok
    cases ok with
    | receiver | omitted => rfl
    | abrupt other => rw [plan,ite_eq_right other]
    | special other later nf =>
      rw [plan,ite_eq_right other]
      dsimp only [after]
      rw [ite_eq_right (fun h => h.elim later (fun eq => by rw [nf] at eq;cases eq))]
    | converted other range =>
      rw [plan,ite_eq_right other]
      dsimp only [after]
      rw [ite_eq_left range]

theorem planned_valid (ok : Planned method receiver arg (.ok k)) : k.Valid := by
  have checked := plan_iff.mpr ok
  cases receiver with
  | none => cases checked
  | some x =>
    cases arg with
    | omitted => cases checked;exact default_valid _
    | supplied y =>
      unfold plan at checked
      dsimp only at checked
      split at checked
      · cases checked
      cases y with
      | none => cases checked
      | some v =>
        cases v with
        | error e => cases checked
        | ok n =>
          have eq : after method x (truncate n) = .ok k := Option.some.inj checked
          rw [after] at eq
          split at eq
          · exact bounded_valid eq
          cases eq;exact default_valid _

theorem invoke_iff : invoke method receiver arg = some out ↔ Executes method receiver arg out := by
  constructor
  · intro ok
    rw [invoke] at ok
    cases ready : plan method receiver arg with
    | none => rw [ready] at ok;cases ok
    | some r =>
      rw [ready] at ok
      have made := plan_iff.mp ready
      cases r with
      | error e => cases ok;exact .abrupt made
      | ok k =>
        have valid := planned_valid made
        cases receiver with
        | none => cases ok
        | some x =>
          change (render k x).map Except.ok = some out at ok
          cases hit : render k x with
          | none => rw [hit] at ok;cases ok
          | some s =>
            rw [hit] at ok
            cases ok
            exact .normal made valid hit (spells valid hit)
  · intro ok
    cases ok with
    | abrupt ready => rw [invoke,plan_iff.mpr ready];rfl
    | normal ready _ hit _ =>
      rw [invoke,plan_iff.mpr ready]
      change (render _ _).map Except.ok = _
      rw [hit];rfl

theorem wrong_receiver (method : Method) (arg : Argument) :
    invoke method none arg = some (.error .typeError) := rfl

theorem abrupt_before_finite (normal : method ≠ .toString) (e : Fault) (x : Number) :
    invoke method (some x) (.supplied (some (.error e))) = some (.error e) :=
  invoke_iff.mpr (.abrupt (.abrupt normal))
end JsProof.Test262.NumberFormat
