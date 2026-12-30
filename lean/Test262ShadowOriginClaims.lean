import Test262ShadowOriginCore

/-!
Check the four source-specified realm selections in order and carry both
construction and execution evidence for all prototypes and exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowOrigin
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Kind where
  | prototype (argument : Datum)
  | errors
  deriving Repr, Lean.ToExpr

structure Program where
  typeof : Text
  kind : Kind
  owners : List Bool
  deriving Repr, Lean.ToExpr

def Kind.Expected : Kind → Prop
  | .prototype d => d = .flag true
  | .errors => True

instance (k : Kind) : Decidable k.Expected := by cases k <;> unfold Kind.Expected <;> infer_instance

def Kind.Effect : Kind → Prop
  | .prototype d =>
    Applies run 2 ⟨3,[]⟩ (wrapped (home false) 0 .check) .undef [.fn (.closure 0 2 .empty)]
      (.normal (.data d),⟨4,[callee]⟩) ∧
      Fresh (home false) 4 [callee] ∧ Fresh (home true) 8 [callee,callee] ∧
      ShadowOrigin.prototype (wrapped (home false) 4 .make) ≠ ShadowOrigin.prototype (wrapped (home true) 10 .constant)
  | .errors =>
    Empty (home false) 0 [] ∧ Return (home false) 0 [] ∧
    Empty (home true) 4 [callee] ∧ Return (home true) 4 [callee] ∧
    ShadowEval.Identifies false .typeError ∧ ShadowEval.Identifies true .typeError ∧
    ShadowEval.constructorId false .typeError ≠ ShadowEval.constructorId true .typeError

theorem established {k : Kind} (ok : k.Expected) : k.Effect := by
  cases k with
  | prototype =>
    cases ok
    exact ⟨invoke_iff.mp rfl,produced _ _ _,produced _ _ _,fun eq =>
      Bool.false_ne_true ((different false true).mp eq)⟩
  | errors =>
    exact ⟨(errors _ _ _).1,(errors _ _ _).2,(errors _ _ _).1,(errors _ _ _).2,
      ShadowEval.identifies _ _,ShadowEval.identifies _ _,fun eq =>
      Bool.false_ne_true ((constructor_unique false true).mp eq)⟩

def Expected (enabled : Bool) (p : Program) :=
  enabled = true ∧ p.typeof = ascii "function" ∧ p.kind.Expected ∧
    p.owners = [false,false,true,true]

instance (enabled : Bool) (p : Program) : Decidable (Expected enabled p) := by
  unfold Expected;infer_instance

def approved (enabled : Bool) (p : Program) := decide (Expected enabled p)

def Observed (enabled : Bool) (p : Program) :=
  Expected enabled p ∧ ShadowEval.Reflected ∧
    ShadowBase.Born ShadowBase.realm ShadowBase.fresh ShadowBase.initial ∧ p.kind.Effect

theorem approved_iff : approved enabled p = true ↔ Observed enabled p := by
  rw [approved,decide_eq_true_eq]
  exact ⟨fun h => ⟨h,ShadowEval.reflected,ShadowBase.created _,established h.2.2.1⟩,fun h => h.1⟩

end JsProof.Test262.ShadowOrigin
