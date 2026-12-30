import Test262StackProbeLoop

/-!
The original loops assert -1 with an explicit unary minus. Store the unsigned magnitude and require 1. An omitted check or different helper profile cannot receive either loop proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackProbe
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

inductive Mode where
  | own | names | property
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | own (s : Text) (present : Bool) (getTag setTag : Text)
  | names (s : Text) (keys names : Nat) (seen enumerable parent : Bool) (json : Text) (copy : Bool)
  | property (getName : Text) (getLength : Nat) (setName : Text) (setLength : Nat)
  deriving Repr, Lean.ToExpr

def approved (mode : Mode) : Program → Bool
  | .own _ present g p =>
    decide (mode = .own ∧ present = false ∧ g = ascii "function" ∧ p = ascii "function")
  | .names _ a b seen e pe json copy =>
    decide (mode = .names ∧ a = 1 ∧ b = 1 ∧ seen = false ∧ e = false ∧ pe = false ∧
      json = ascii "{}" ∧ copy = false)
  | .property g n p m =>
    decide (mode = .property ∧ g = ascii Role.get.label ∧ n = Role.get.length ∧
      p = ascii Role.set.label ∧ m = Role.set.length)

def Observed (mode : Mode) : Program → Prop
  | .own s present g p => mode = .own ∧ present = false ∧ g = ascii "function" ∧ p = ascii "function" ∧
      ∃ t, Each false s start group t ∧ Frame t
  | .names s a b seen e pe json copy =>
    mode = .names ∧ a = 1 ∧ b = 1 ∧ seen = false ∧ e = false ∧ pe = false ∧
      json = ascii "{}" ∧ copy = false ∧ ∃ t, Each true s start group t ∧ Frame t
  | .property g n p m =>
    mode = .property ∧ g = ascii Role.get.label ∧ n = Role.get.length ∧
      p = ascii Role.set.label ∧ m = Role.set.length ∧ Helper start (deleted start)

theorem approved_iff : approved mode p = true ↔ Observed mode p := by
  cases p <;> rw [approved,Observed,decide_eq_true_eq]
  · exact ⟨fun ⟨m,a,g,s⟩ => ⟨m,a,g,s,visit _ _ _ initial⟩,fun ⟨m,a,g,s,_⟩ => ⟨m,a,g,s⟩⟩
  · exact ⟨fun ⟨m,a,b,c,d,e,f,g⟩ => ⟨m,a,b,c,d,e,f,g,visit _ _ _ initial⟩,
      fun ⟨m,a,b,c,d,e,f,g,_⟩ => ⟨m,a,b,c,d,e,f,g⟩⟩
  · exact ⟨fun ⟨m,a,b,c,d⟩ => ⟨m,a,b,c,d,helper initial⟩,
      fun ⟨m,a,b,c,d,_⟩ => ⟨m,a,b,c,d⟩⟩

end JsProof.Test262.StackProbe
