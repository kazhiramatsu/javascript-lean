import Test262ClassDynamicProbe

/-!
Only the supplied parameter environment is visible in these bodies.
The Number operands and expected literal values use the same exact
arithmetic as compound assignment. A missing argument is undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def argument (code : Code) (arg : Nat) (x : String) : Option V := do
  return .primitive (← GeneratorMeta.formal x code.parameters [.number (.ofNat arg)])

def multiply (code : Code) (arg : Nat) (x : String) (n : Nat) : Option V := do
  let a ← argument code arg x
  let .normal v ← Compound.compute .mul a (num n) | none
  return v

def apply (code : Code) (arg : Nat) : Option V := do
  match code.body with
  | .sum x y =>
    let a ← argument code arg x
    let b ← argument code arg y
    let .normal v ← Compound.compute .add a b | none
    return v
  | .times x n => multiply code arg x n
  | .empty => return .undef
  | .pair .. => none

def Multiplied (code : Code) (arg : Nat) (x : String) (n : Nat) (v : V) :=
  ∃ a, argument code arg x = some a ∧ Compound.compute .mul a (num n) = some (.normal v)

def Applied (code : Code) (arg : Nat) (v : V) : Prop :=
  match code.body with
  | .sum x y =>
    ∃ a b, argument code arg x = some a ∧ argument code arg y = some b ∧
      Compound.compute .add a b = some (.normal v)
  | .times x n => Multiplied code arg x n v
  | .empty => v = .undef
  | .pair .. => False

variable {code : Code} {arg n : Nat} {x : String} {v : V}

theorem multiply_iff : multiply code arg x n = some v ↔ Multiplied code arg x n v := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := unpack ok
    obtain ⟨out,ran,done⟩ := unpack ok
    cases out <;> cases done
    exact ⟨_,first,ran⟩
  · rintro ⟨_,first,ran⟩
    exact repack first (repack ran rfl)

theorem apply_iff : apply code arg = some v ↔ Applied code arg v := by
  unfold apply Applied
  cases code.body with
  | empty => exact ⟨fun ok => (Option.some.inj ok).symm,fun x => congrArg some (Eq.symm x)⟩
  | times _ _ => exact multiply_iff
  | pair _ _ _ => constructor <;> intro bad <;> cases bad
  | sum _ _ =>
    constructor
    · intro ok
      obtain ⟨_,a,ok⟩ := unpack ok
      obtain ⟨_,b,ok⟩ := unpack ok
      obtain ⟨out,ran,done⟩ := unpack ok
      cases out <;> cases done
      exact ⟨_,_,a,b,ran⟩
    · rintro ⟨_,_,a,b,ran⟩
      exact repack a (repack b (repack ran rfl))

def call (r : Result) (arg expected : Nat) : Option Graph := do
  let v ← apply r.code arg
  guard (decide (v = num expected))
  return r.graphOf

theorem call_iff {r : Result} {t : Graph} :
    call r arg n = some t ↔ Applied r.code arg (num n) ∧ t = r.graphOf := by
  constructor
  · intro ok
    obtain ⟨_,ran,ok⟩ := unpack ok
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded eq)] at ran
    exact ⟨apply_iff.mp ran,rfl⟩
  · rintro ⟨ran,rfl⟩
    exact repack (apply_iff.mpr ran) (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)
end JsProof.Test262.ClassDynamic
