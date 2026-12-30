import Test262RegExpForcedIndexOps

/-! The certificate states exactly where the engine hypothesis enters.
The same final heap is obtained for every engine satisfying the two
pointwise equations. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpForcedIndex
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text Frame library)
open Compound.Power (Engine Inputs ExactAt represents)
open RegExpClosures (localVar write)
open StringScripts (getter)
open RegExpExecArguments (Saw read saw)

structure Program where
  values : Data
  initialExponent : Nat
  expectedExponent : Nat
  deriving Repr, Lean.ToExpr

def check (p : Program) :=
  decide (p.initialExponent ≤ 54 ∧ p.expectedExponent ≤ 54) &&
    (run p.values (power p.initialExponent) (power p.expectedExponent)).isSome

def premised (p : Program) (engine : Engine) :=
  ExactAt engine 2 p.initialExponent ∧ ExactAt engine 2 p.expectedExponent

structure Verified (p : Program) : Prop where
  left : Inputs 2 p.initialExponent
  right : Inputs 2 p.expectedExponent
  finished : ∃ t, ∀ engine, premised p engine →
    Finished p.values (engine (.ofNat 2) (.ofNat p.initialExponent))
      (engine (.ofNat 2) (.ofNat p.expectedExponent)) t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,result⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,smaller⟩ := of_decide_eq_true valid
  cases success : run p.values (power p.initialExponent) (power p.expectedExponent) with
  | none => rw [success] at result; cases result
  | some t =>
    refine ⟨represents_power small,represents_power smaller,t,?_⟩
    rintro engine ⟨left,right⟩
    unfold ExactAt at left right
    rw [left,right]
    exact finished success

theorem at_limit (proof : Verified p) (high : p.initialExponent = 54)
    (cap : p.expectedExponent = 53) (engine : Engine) (yes : premised p engine) :
    RegExpExec.index p.values.subject false (engine (.ofNat 2) (.ofNat p.initialExponent)) =
      engine (.ofNat 2) (.ofNat p.expectedExponent) := by
  obtain ⟨t,completed⟩ := proof.finished
  have small : p.values.subject.length ≤ ArraySearch.limit :=
    (completed engine yes).inputs.2.1.2
  unfold premised at yes
  rw [high,cap] at yes ⊢
  exact (boundary yes.1 yes.2 small false).2.2

end JsProof.Test262.RegExpForcedIndex
