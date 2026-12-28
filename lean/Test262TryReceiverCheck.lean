import Test262TryReceiverLaws

/-!
The final property is checked even when the source tests only the captured local. Observe the three local probes and both distinct locations, or observe the explicit result variable with SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryReceiver
open TryCatch (World fetch property)
open JsProof.Values (Text)
open GeneratorMeta (unpack repack)

def expectedWrite (p : Program) :=
  match p.src with
  | .replace other => other
  | _ => p.first

def confirm (p : Program) (s : World) : Bool :=
  let observed := property s (.object 1) p.first.name
  decide (observed = some (expectedWrite p).valueOf) &&
  match p.src with
  | .localName initial _ _ _ =>
    decide (fetch false p.first.name s = some (text initial)) &&
    decide (fetch false "res1" s = some (flag true)) &&
    decide (fetch false "res2" s = some (flag true)) &&
    decide (fetch false "res3" s = some (flag true))
  | _ =>
    match fetch false "result" s with
    | some (.primitive v) => Harness.same v (.text p.result)
    | _ => false

def Confirmed (p : Program) (s : World) : Prop :=
  property s (.object 1) p.first.name = some (expectedWrite p).valueOf ∧
  match p.src with
  | .localName initial _ _ _ =>
    fetch false p.first.name s = some (text initial) ∧
    fetch false "res1" s = some (flag true) ∧
    fetch false "res2" s = some (flag true) ∧
    fetch false "res3" s = some (flag true)
  | _ => fetch false "result" s = some (text p.result)

theorem confirm_iff {p : Program} {s} : confirm p s = true ↔ Confirmed p s := by
  unfold confirm Confirmed
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_iff]
  apply and_congr_right
  intro _
  suffices same :
      (match fetch false "result" s with
      | some (.primitive v) => Harness.same v (.text p.result)
      | _ => false) = true ↔ fetch false "result" s = some (text p.result) by
    cases h : p.src with
    | localName =>
      dsimp only
      rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
        decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
        and_assoc,and_assoc]
    | _ => exact same
  cases got : fetch false "result" s with
  | none => constructor <;> intro h <;> cases h
  | some v =>
    cases v with
    | primitive x =>
      constructor
      · intro h;rw [(Harness.same_iff x (.text p.result)).mp h];rfl
      · intro h;cases h;exact (Harness.same_iff _ _).mpr rfl
    | _ => constructor <;> intro h <;> cases h

def check (p : Program) :=
  match p.run with
  | some t => confirm p t
  | none => false

def Observed (p : Program) : Prop := ∃ t, Executed p t ∧ Confirmed p t

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    unfold check at ok
    cases h : p.run with
    | none => rw [h] at ok;cases ok
    | some t => rw [h] at ok;exact ⟨_,run_iff.mp h,confirm_iff.mp ok⟩
  · rintro ⟨t,ran,hit⟩
    rw [check,run_iff.mpr ran]
    exact confirm_iff.mpr hit

theorem separated {name initial one two three changed result}
    (ok : Observed ⟨.localName initial one two three,⟨name,changed⟩,result⟩) :
    ∃ t, fetch false name t = some (text initial) ∧
      property t (.object 1) name = some (text changed) ∧
      fetch false "res1" t = some (flag true) ∧
      fetch false "res2" t = some (flag true) ∧
      fetch false "res3" t = some (flag true) := by
  obtain ⟨t,_,updated,tests⟩ := ok
  exact ⟨t,tests.1,updated,tests.2⟩

end JsProof.Test262.TryReceiver
