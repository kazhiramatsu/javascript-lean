import FlowLinkedInput

/-!
The caller permits every BigInt. A write inside its argument establishes
the helper's private precondition. The constant assignment has a skipped
right operand. A first argument that throws also suppresses all later ones.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace UserProof
open JsProof.Flow JsProof.JSCert.FlowBridge
open JsProof.JSCert.FlowBridge.Require

def quotient (x : Int) := Int.tdiv 12 x
def expected (x : Int) := if x = 0 then 12 else quotient x

def contracts : Contracts := [
  bigint "normalized" (fun _ => True) expected,
  bigint "skipped" (fun _ => True) expected,
  single "stopped" big (fun _ => True) (fun _ => .error .rangeError),
  two "first" (fun _ _ => True) (fun a _ => .ok (big a)),
  bigint "divide" (fun d => d ≠ 0) quotient]

theorem goals : Obligations.All contracts FlowLinkedInput.entries contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      rcases x with (_|k)|k
      · exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨rfl,1,rfl,by decide +kernel⟩,trivial⟩
      · exact ⟨⟨trivial,trivial⟩,⟨rfl,Int.ofNat (k+1),rfl,by intro h; cases h⟩,trivial⟩
      · exact ⟨⟨trivial,trivial⟩,⟨rfl,Int.negSucc k,rfl,by intro h; cases h⟩,trivial⟩
    · intro x _
      rcases x with (_|k)|k <;> rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨trivial,Frames.after_iff.mpr ?_⟩
      intro y hit
      cases hit
      refine ⟨trivial,?_⟩
      rcases x with (_|k)|k
      · exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,⟨rfl,1,rfl,by decide +kernel⟩,trivial⟩
      · exact ⟨⟨trivial,trivial⟩,⟨rfl,Int.ofNat (k+1),rfl,by intro h; cases h⟩,trivial⟩
      · exact ⟨⟨trivial,trivial⟩,⟨rfl,Int.negSucc k,rfl,by intro h; cases h⟩,trivial⟩
    · intro x _
      rcases x with (_|k)|k <;> rfl
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      exact ⟨⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩,trivial⟩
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
