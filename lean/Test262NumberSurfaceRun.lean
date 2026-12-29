import Test262NumberSurfaceSnapshot

set_option backward.match.sparseCases false
namespace JsProof.Test262.NumberSurface
open Objects
open Values (Text Datum Number)
open DescriptorScripts (Modes)
open IntrinsicOwn (Reads)

inductive Program where
  | own (k : Text) (arity : Option Nat)
  | parent (yes : Bool)
  | visible (k : Constant) (hidden : Bool)
  | frozen (k : Constant)
  | unchanged (k : Constant) (n : Nat)
  | deletion (k : Constant) (answer : Bool)
  | finite (k : Constant) (trial : Option Nat) (yes : Bool)
  | snapshot (k : Constant) (setter getter value : Datum)
  | linked (a b : Alias) (w e c : Bool)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .own .. | .parent .. | .visible .. | .finite _ none _ => false
  | _ => true

def trial (k : Constant) : Option Nat → Bool
  | none => true
  | some n => decide (k.value ≠ Number.ofNat n)

def Tried (k : Constant) (v : Option Nat) :=
  ∀ n, v = some n → ∀ call, Properties.WriteProbe call world k.holder k.key
    (.primitive (.number k.value)) (.primitive (.number (.ofNat n))) false world

theorem tried {k : Constant} {v : Option Nat} (ok : trial k v = true) : Tried k v := by
  intro n eq
  rw [eq,trial] at ok
  exact explicit_trial k _ (of_decide_eq_true ok)

def lengthOK : Option Nat → Bool
  | none => true
  | some n => decide (Number.ofNat n = Number.ofNat 1)

def LengthChecked (arity : Option Nat) :=
  ∀ n, arity = some n →
    Reads world number (PrototypeGlobals.key "length") (.primitive (.number (.ofNat n)))

theorem arity {a : Option Nat} (ok : lengthOK a = true) : LengthChecked a := by
  intro n eq
  rw [eq,lengthOK] at ok
  rw [show Number.ofNat n = Number.ofNat 1 from of_decide_eq_true ok]
  exact fun _ => get_iff.mpr rfl

def check (_ : Modes) (helper : Bool) (p : Program) : Bool :=
  (p.helper == helper) && match p with
  | .own k a => (constructorNode.own (.string k)).isSome && lengthOK a
  | .parent yes | .visible _ yes => yes
  | .frozen k => !k.explicitTrial
  | .unchanged k n => trial k (some n)
  | .deletion _ yes => !yes
  | .finite k v yes => trial k v && (k.value.isFinite == yes)
  | .snapshot k setter getter value =>
    !k.explicitTrial && Harness.same setter .undef && Harness.same getter .undef &&
      Harness.same value (.number k.value)
  | .linked a b w e c => decide (a = b ∧ w = a.mutable ∧ e = false ∧ c = a.mutable)

def Verified (helper : Bool) (p : Program) : Prop :=
  p.helper = helper ∧ match p with
  | .own k a => IntrinsicOwn.Present world number (.string k) true ∧ LengthChecked a
  | .parent yes => ∀ r, Lineage.isPrototypeOf r world (.object functionProto) (.object number) =
      some (.normal yes,world)
  | .visible k hidden => hidden = true ∧ ¬ Properties.Enumerates world k.holder k.key
  | .frozen k => k.explicitTrial = false ∧ Inspected k
  | .unchanged k n =>
    Reads world k.holder k.key (.primitive (.number k.value)) ∧ Tried k (some n)
  | .deletion k yes => yes = false ∧ PrototypeGuards.Refuses world k.holder k.key
  | .finite k v yes => Tried k v ∧ Reads world k.holder k.key (.primitive (.number k.value)) ∧
      k.value.isFinite = yes
  | .snapshot k setter getter value =>
    k.explicitTrial = false ∧ setter = .undef ∧ getter = .undef ∧
      value = .number k.value ∧ Snapshot k
  | .linked a b w e c => a = b ∧ w = a.mutable ∧ e = false ∧ c = a.mutable ∧ CheckedAlias a

theorem verified {m : Modes} {helper : Bool} {p : Program}
    (ok : check m helper p = true) : Verified helper p := by
  obtain ⟨kind,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq kind,?_⟩
  cases p with
  | own k a =>
    obtain ⟨own,valid⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨⟨constructorNode,rfl,own⟩,arity valid⟩
  | parent yes =>
    change yes = true at ok
    cases ok
    exact lineage
  | visible k => exact ⟨ok,((inspected k).1 (fun _ _ _ h => (.typeError,h))).2.1⟩
  | frozen k => exact ⟨(by rw [Bool.not_eq_true'] at *; exact ok),inspected k⟩
  | unchanged k => exact ⟨readable k,tried ok⟩
  | deletion k => exact ⟨(by rw [Bool.not_eq_true'] at *; exact ok),(inspected k).2⟩
  | finite k =>
    obtain ⟨hit,answer⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨tried hit,readable k,eq_of_beq answer⟩
  | snapshot k =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨automatic,e⟩ := Bool.and_eq_true_iff.mp c
    exact ⟨(by rw [Bool.not_eq_true'] at *; exact automatic),(Harness.same_iff _ _).mp e,
      (Harness.same_iff _ _).mp d,(Harness.same_iff _ _).mp b,snapshot k⟩
  | linked a b w e c =>
    have good : a = b ∧ w = a.mutable ∧ e = false ∧ c = a.mutable := of_decide_eq_true ok
    exact ⟨good.1,good.2.1,good.2.2.1,good.2.2.2,checked_alias a⟩

end JsProof.Test262.NumberSurface
