import FlowLinkedInput

/-! The divisor must be nonzero on every reached call. -/
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow JsProof.JSCert.FlowBridge
open JsProof.JSCert.FlowBridge.Require

def quotient (x : Int) : Int := Int.tdiv 12 x
def magnitude (x : Int) := if x < 0 then -x else x

def contracts : Contracts := [
  bigint "safe" (fun _ => True) quotient,
  bigint "absolute" (fun _ => True) magnitude,
  single "early" big (fun _ => True) (fun _ => .error .typeError),
  bigint "divide" (fun d => d ≠ 0) quotient]

theorem goals : Obligations.All contracts FlowLinkedInput.entries contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨⟨trivial,trivial⟩,?_⟩
      change if decide (x = 0) then True else _
      split
      · trivial
      · next nz =>
        have ne : x ≠ 0 := fun eq => nz (decide_eq_true eq)
        refine ⟨⟨⟨trivial,trivial⟩,⟨rfl,x,rfl,ne⟩,trivial⟩,?_⟩
        exact Frames.after_iff.mpr (fun _ _ => trivial)
    · intro x _
      change Exponent.result (if decide (x = 0) then .ok 0 else
        Integers.step (Integers.calculate 12 x .div) (fun v => .ok v)) = .ok (big (quotient x))
      by_cases eq : x = 0
      · subst x; rfl
      · rw [decide_eq_false eq,ite_eq_right (by decide),Integers.calculate,ite_eq_right eq]
        rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro h x _
      refine ⟨⟨⟨trivial,trivial⟩,?_⟩,Frames.after_iff.mpr (fun _ _ => trivial)⟩
      change if decide (x < 0) then True else True
      split <;> trivial
    · intro x _
      change Exponent.result (Integers.step (if decide (x < 0) then .ok (-x) else .ok x)
        (fun v => .ok v)) = .ok (big (magnitude x))
      by_cases negative : x < 0
      · rw [decide_eq_true negative,magnitude,ite_eq_left negative]; rfl
      · rw [decide_eq_false negative,magnitude,ite_eq_right negative]; rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro h x _; exact ⟨trivial,trivial⟩
    · intro x _; rfl
  · apply Obligations.unary (x := "d") (witness := 1) rfl rfl (by decide +kernel)
    · intro h x _; trivial
    · intro x nonzero
      change Exponent.result (Integers.calculate 12 x .div) = .ok (big (quotient x))
      rw [Integers.calculate,ite_eq_right nonzero]
      rfl

theorem checked : Verified FlowInput.program contracts := FlowLinkedInput.verified goals

end UserProof
