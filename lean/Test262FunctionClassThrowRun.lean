import Test262FunctionClassThrowRead

/-! The actual constructor and its realm are computed before the
assertion is consulted. A second theorem exposes a wrong-realm result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
namespace JsProof.Test262.FunctionClassThrow
open Objects ErrorRealm
open Values (Text)
open Assign (bind_some_iff)

def actual (owner : Origin) : Form → Bool → Option Fault
  | .implicit _, false => some ⟨owner,.typeError⟩
  | .derived _ b, true => some ⟨.caller,b.tag⟩
  | _,_ => none

inductive Raises (owner : Origin) : Form → Bool → Fault → Prop where
  | call : DefaultCall owner name e → Raises owner (.implicit name) false e
  | construct : DerivedCall owner named b e → Raises owner (.derived named b) true e

theorem actual_iff : actual owner form useNew = some e ↔ Raises owner form useNew e := by
  constructor
  · cases form <;> cases useNew <;> intro eq <;> cases eq
    · exact .call (default_call ..)
    · exact .construct (derived_call ..)
  · intro run
    cases run with
    | call h => rw [default_locality h];rfl
    | construct h => rw [derived_locality h];rfl

def outcome (p : Program) :=
  p.route.resolve.bind fun shape => actual p.route.site shape p.construct

def Thrown (p : Program) (e : Fault) := ∃ shape, Resolves p.route shape ∧
  Raises p.route.site shape p.construct e

theorem thrown {p : Program} (ok : outcome p = some e) : Thrown p e := by
  obtain ⟨form,read,run⟩ := bind_some_iff.mp ok
  exact ⟨form,resolved read,actual_iff.mp run⟩

def check (p : Program) :=
  match outcome p with
  | some e => decide (e.identity = p.expected.identity)
  | none => false

def Verified (p : Program) := ∃ e, Thrown p e ∧ Catch e p.expected

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases h : outcome p with
  | none => rw [h] at ok;cases ok
  | some e =>
    rw [h] at ok
    exact ⟨e,thrown h,caught_iff.mpr (rigid (of_decide_eq_true ok))⟩

theorem mismatch {p : Program} (ok : outcome p = some e) (bad : check p = false) :
    Thrown p e ∧ ¬ Catch e p.expected := by
  refine ⟨thrown ok,fun caught => ?_⟩
  rw [check,ok] at bad
  have same : e.identity = p.expected.identity := congrArg Fault.identity (caught_iff.mp caught)
  exact Bool.noConfusion ((decide_eq_true same).symm.trans bad)

end JsProof.Test262.FunctionClassThrow
