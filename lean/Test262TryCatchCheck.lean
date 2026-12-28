import Test262TryCatchOptional

/-!
Every checked program runs with both values of the strict flag on the environment record. A successful observation can be inverted to an ordinary control-flow derivation or a thrown error at the callback boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Values (Datum)

inductive Program where
  | declaration (p : Decl)
  | scope (x y : Nat)
  | lexical (p : Block)
  | replace
  deriving Lean.ToExpr

def result (expected : Datum) : Option V → Bool
  | some (.primitive v) => Harness.same v expected
  | _ => false

theorem result_iff {expected : Datum} {r} :
    result expected r = true ↔ r = some (.primitive expected) := by
  cases r with
  | none => constructor <;> intro h <;> cases h
  | some x =>
    cases x with
    | primitive a =>
      constructor
      · intro h;rw [(Harness.same_iff a expected).mp h]
      · intro h;cases h;exact (Harness.same_iff _ _).mpr rfl
    | _ => constructor <;> intro h <;> cases h

def agrees (strict : Bool) : Program → Bool
  | .declaration d => result d.expected (d.answer strict)
  | .scope x y => result (.flag true) (examined strict x y)
  | .lexical b =>
    match b.observe strict with
    | some (.object 5) => true
    | _ => false
  | .replace =>
    match tester (realm [] [] {}) with
    | some (.error (.object 4),_) => true
    | _ => false

def Passed (strict : Bool) : Program → Prop
  | .declaration d => d.Right strict
  | .scope x y => Examined strict x y
  | .lexical b => b.Passed strict
  | .replace => TryFlow.Called .undef .undef (TryFlow.raise (.object 3)) (some replacement)
      none (realm [] [] {}) (.error (.object 4)) (realm [] [] {})

theorem agrees_iff {p strict} : agrees strict p = true ↔ Passed strict p := by
  cases p with
  | declaration d => exact result_iff.trans declaration_iff
  | scope x y => exact result_iff.trans examined_iff
  | lexical b =>
    rw [Passed,←lexical_iff,agrees]
    constructor
    · intro hit
      split at hit
      · assumption
      · cases hit
    · intro ok;rw [ok];rfl
  | replace => exact ⟨fun _ => replacement_throws _,fun _ => rfl⟩

def check (p : Program) := agrees false p && agrees true p
def Observed (p : Program) : Prop := ∀ strict, Passed strict p

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,agrees_iff,agrees_iff]
  constructor
  · rintro ⟨sloppy,strict⟩ mode; cases mode <;> assumption
  · intro h;exact ⟨h false,h true⟩

end JsProof.Test262.TryCatch
