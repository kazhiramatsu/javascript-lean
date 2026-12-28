import Test262TemporalFieldOrderRead

/-!
A partial recognizer for two late failures. A valid MonthCode can
be unusable for ISO 8601 despite any overflow policy. A positive
out-of-range hour only fails under the reject policy. Other outcomes
stay outside this recognizer and earn no proof.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldOrder
open Objects Objects.Temporal
open Objects.Temporal.Observed
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

open Objects.Temporal.FieldOrder
open TemporalTypes (Part)

inductive Reason where
  | calendar (c : Code)
  | clock (hour : Nat)
  deriving Repr, DecidableEq

def failure (p : Program) : Option Reason := do
  if p.site.family = .time then
    let .int (.ofNat n) ← TemporalTypes.lookup .hour p.argument | none
    let .text mode ← fetch .overflow p.bag | none
    guard (mode = ascii "reject" ∧ 24 ≤ n)
    return .clock n
  else
    let .text code ← TemporalTypes.lookup .monthCode p.argument | none
    let c ← parseCode code
    guard (c.iso = none)
    return .calendar c

inductive Invalid (p : Program) : Reason → Prop where
  | calendar {s c} : p.site.family ≠ .time →
      TemporalTypes.lookup .monthCode p.argument = some (.text s) →
      parseCode s = some c → c.iso = none → Invalid p (.calendar c)
  | clock {h} : p.site.family = .time →
      TemporalTypes.lookup .hour p.argument = some (.int (.ofNat h)) →
      fetch .overflow p.bag = some (.text (ascii "reject")) →
      24 ≤ h → Invalid p (.clock h)

variable {p : Program} {cause : Reason}

theorem invalid_iff : failure p = some cause ↔ Invalid p cause := by
  constructor
  · intro ok
    unfold failure at ok
    split at ok
    · rename_i family
      obtain ⟨hour,hit,ok⟩ := Assign.bind_some_iff.mp ok
      match hour with
      | .int (.ofNat n) =>
        obtain ⟨v,mode,ok⟩ := Assign.bind_some_iff.mp ok
        cases v with
        | text value =>
          obtain ⟨_,checked,ok⟩ := Assign.bind_some_iff.mp ok
          cases ok
          unfold guard at checked
          split at checked
          · rename_i equal
            rw [equal.1] at mode
            exact .clock family hit mode equal.2
          · cases checked
        | natural | absent => cases ok
      | .text _ | .int (.negSucc _) | .inf => cases ok
    · rename_i family
      obtain ⟨a,hit,ok⟩ := Assign.bind_some_iff.mp ok
      cases a with
      | text value =>
        obtain ⟨c,grammar,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,checked,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        unfold guard at checked
        split at checked
        · exact .calendar family hit grammar (by assumption)
        · cases checked
      | int | inf => cases ok
  · intro h
    cases h with
    | clock time hit mode exceeds =>
      rw [failure,ite_eq_left time,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [mode]
      dsimp only [Option.bind,guard]
      rw [ite_eq_left ⟨rfl,exceeds⟩]
      rfl
    | calendar other hit grammar bad =>
      rw [failure,ite_eq_right other,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [grammar]
      dsimp only [Option.bind,guard]
      rw [ite_eq_left bad]
      rfl

theorem Invalid.unique {other} (ok : Invalid p cause) (alt : Invalid p other) : cause = other :=
  Option.some.inj ((invalid_iff.mpr ok).symm.trans (invalid_iff.mpr alt))

theorem clock_invalid {n} (h : Invalid p (.clock n)) (base : Time) :
    Time.valid {base with hour := n} = false := by
  cases h with
  | clock _ _ _ bound =>
    exact decide_eq_false (fun ok => Nat.not_lt_of_le bound ok.1)

theorem month_invalid {c} (h : Invalid p (.calendar c)) :
    c.leap = true ∨ 12 < c.number := by
  cases h with
  | calendar _ _ _ bad =>
    unfold Code.iso at bad
    split at bad
    · rename_i reason
      rw [Bool.or_eq_true,decide_eq_true_eq] at reason
      exact reason
    · cases bad

end JsProof.Test262.TemporalFieldOrder
