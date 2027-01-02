import FlowLinkedInput

/-! The public API permits zero. The private divisor must be nonzero. -/
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow JsProof.JSCert.FlowBridge
open JsProof.JSCert.FlowBridge.Require

def quotient (x : Int) : Int := Int.tdiv 12 x

def protectedDivide := bigint "divide" (fun d => d ≠ 0) quotient

def contracts : Contracts := [
  bigint "safe" (fun _ => True) quotient,
  single "early" big (fun _ => True) (fun _ => .error .typeError),
  two "first" (fun _ _ => True) (fun a _ => .ok (big a)),
  protectedDivide]

theorem goals : Obligations.All contracts FlowLinkedInput.entries contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨trivial,?_⟩
      change decide (x ≠ 0) = true → _
      intro selected
      exact ⟨⟨trivial,trivial⟩,⟨rfl,x,rfl,of_decide_eq_true selected⟩,trivial⟩
    · intro x _
      change Exponent.result (if decide (x ≠ 0) = true then Integers.calculate 12 x .div else .ok x)
        = .ok (big (quotient x))
      by_cases zero : x = 0
      · subst x; rfl
      · rw [decide_eq_true zero,ite_eq_left rfl,Integers.calculate,ite_eq_right zero]
        rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      exact ⟨⟨trivial,trivial⟩,trivial⟩
    · intro x _; rfl
  · apply Obligations.binary (x := "a") (y := "b") (a := 0) (b := 0) rfl rfl
      (by decide +kernel) trivial
    · intro heap a b _; trivial
    · intro a b _; rfl
  · apply Obligations.unary (x := "d") (witness := 1) rfl rfl (by decide +kernel)
    · intro heap d _; trivial
    · intro d nz
      change Exponent.result (Integers.calculate 12 d .div) = .ok (big (quotient d))
      rw [Integers.calculate,ite_eq_right nz]
      rfl

theorem checked : Verified FlowInput.program contracts := FlowLinkedInput.verified goals

end UserProof
