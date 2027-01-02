import FlowLinkedInput

/-! Logical writes establish the first call's precondition. Both writes
in skipped are suppressed, including their right operands. -/
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow JsProof.JSCert.FlowBridge
open JsProof.JSCert.FlowBridge.Require

def quotient (x : Int) := Int.tdiv 12 x
def safe (x : Int) := if x = 0 then 12 else quotient x

def contracts : Contracts := [
  bigint "safe" (fun _ => True) safe,
  bigint "skipped" (fun _ => True) id,
  bigint "divide" (fun d => d ≠ 0) quotient]

theorem goals : Obligations.All contracts FlowLinkedInput.entries contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨fun _ => trivial,Frames.after_iff.mpr ?_⟩
      intro log hit
      change (if !JsProof.Flow.truth (big x) then .ok [("x",1)] else .ok [] : Pieces.Outcome) = .ok log at hit
      by_cases eq : x = 0
      · subst x
        cases hit
        exact ⟨⟨trivial,trivial⟩,⟨rfl,1,rfl,by decide +kernel⟩,trivial⟩
      · have yes : JsProof.Flow.truth (big x) = true := (Comma.truth (big x)).trans (decide_eq_true eq)
        rw [yes,ite_eq_right (by decide)] at hit
        cases hit
        exact ⟨⟨trivial,trivial⟩,⟨rfl,x,rfl,eq⟩,trivial⟩
    · intro x _
      change Exponent.result (Pieces.boundary
        (if !JsProof.Flow.truth (big x) then .ok [("x",1)] else .ok []) (fun _ => x)
        (fun f => Integers.calculate 12 (f "x") .div)) = .ok (big (safe x))
      by_cases eq : x = 0
      · subst x; rfl
      · have yes : JsProof.Flow.truth (big x) = true := (Comma.truth (big x)).trans (decide_eq_true eq)
        rw [yes,ite_eq_right (by decide)]
        change Exponent.result (Integers.calculate 12 x .div) = .ok (big (safe x))
        rw [Integers.calculate,ite_eq_right eq,safe,ite_eq_right eq]
        rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨trivial,Frames.after_iff.mpr ?_⟩
      intro y same
      cases same
      refine ⟨(fun eq => by cases eq),Frames.after_iff.mpr ?_⟩
      intro first hit
      cases hit
      refine ⟨(fun eq => by cases eq),Frames.after_iff.mpr ?_⟩
      intro second step
      cases step
      trivial
    · intro x _; rfl
  · apply Obligations.unary (x := "d") (witness := 1) rfl rfl (by decide +kernel)
    · intro h x _; trivial
    · intro x nonzero
      change Exponent.result (Integers.calculate 12 x .div) = .ok (big (quotient x))
      rw [Integers.calculate,ite_eq_right nonzero]
      rfl

theorem checked : Verified FlowInput.program contracts := FlowLinkedInput.verified goals

end UserProof
