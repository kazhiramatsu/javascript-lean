import Test262FunctionFinallyReturnRules

/-! Returning or throwing replaces the trailing statement. Falling through reaches an optional literal return, with implicit undefined at the boundary. In the caller, each caught check starts with false and only the expected payload can set the flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

structure Function where
  statement : Statement
  trailing : Option Nat
  deriving Lean.ToExpr

def fallback (f : Function) := (f.trailing.map value).getD .undef

def invoke (f : Function) := TryFlow.discharge (fallback f) (run f.statement)

def Called (f : Function) (out : Except Datum Datum) :=
  ∃ r, Executed f.statement r ∧ TryFlow.Discharged (fallback f) r out

theorem called_iff {f x} : invoke f = some x ↔ Called f x := by
  constructor
  · intro hit
    exact ⟨_,executed _,TryFlow.discharge_iff.mp hit⟩
  · rintro ⟨r,h,k⟩
    rw [invoke,executed_iff.mp h,TryFlow.discharge_iff]
    exact k

def result : Except Datum Datum → Exit
  | .ok x => .normal (some x)
  | .error x => .thrown x

def caller (out : Except Datum Datum) : Action Bool Datum := fun s => some (result out,s)

def assertPayload (n : Nat) : TryFlow.Handler Bool Datum := fun v _ =>
  if v = value n then some (.normal (some (.flag true)),true) else none

def recovery (n : Nat) (out : Except Datum Datum) : Bool :=
  match TryFlow.run .undef (caller out) (some (assertPayload n)) none false with
  | some (.normal _,true) => true
  | _ => false

def Caught (n : Nat) (out : Except Datum Datum) :=
  out = .error (value n) ∧
    Execution .undef (caller out) (some (assertPayload n)) none false
      (.normal (some (.flag true)),true)

theorem recovered {n out} (ok : recovery n out = true) : Caught n out := by
  cases out with
  | ok => cases ok
  | error err =>
    by_cases same : err = value n
    · subst err
      exact ⟨rfl,TryFlow.caught (x:=value n) (t:=false)
        (e:=.normal (some (.flag true))) rfl (by rw [assertPayload,ite_eq_left rfl])⟩
    · have fail : TryFlow.run .undef (caller (.error err)) (some (assertPayload n)) none false =
          none := by
        change (assertPayload n err false >>= TryFlow.clean .undef none) = _
        rw [assertPayload,ite_eq_right same]
        rfl
      rw [recovery,fail] at ok
      cases ok

end JsProof.Test262.FunctionFinallyReturn
