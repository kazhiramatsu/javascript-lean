import FlowIntegerInput

/-! Only the behavioral requirements and their arithmetic proofs live here.
The source module supplies the entire implementation. -/
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
namespace UserProof
open JsProof.Flow JsProof.Test262 JsProof.JSCert.FlowBridge
open JsProof.JSCert.FlowBridge.Require

def quotient (i : Int) : Reply :=
  if i = 0 then .error .rangeError else .ok (big (Int.tdiv 12 i))

def maybe (i j : Int) : Reply :=
  if j = 0 then .ok (big 0) else .ok (big (i.tdiv j))

def contracts : Contracts :=
  [single "divide" big (fun _ => True) quotient,
   bigint "identity" (fun _ => True) id,
   two "together" (fun _ _ => True) (fun x y => .ok (big ((x+y)*2))),
   two "maybe" (fun _ _ => True) maybe,
   single "impossible" big (fun _ => True) (fun _ => .error .typeError)]

theorem goals : Require.All FlowInput.program FlowIntegerInput.entries contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  · apply Require.unary (x := "x") (witness := 0) rfl rfl trivial
    intro i _
    change Exponent.result (Integers.calculate 12 i .div) = quotient i
    rw [Integers.calculate,quotient]
    split <;> rfl
  · apply Require.unary (x := "x") (witness := 0) rfl rfl trivial
    intro i _
    change (.ok (big (BinaryScript.Big.complement (BinaryScript.Big.complement i))) : Reply) =
      .ok (big i)
    rw [BinaryScript.Big.involution]
  · apply Require.binary (x := "x") (y := "y") (a := 0) (b := 0) rfl rfl (by decide +kernel) trivial
    intro i j _
    rfl
  · apply Require.binary (x := "n") (y := "d") (a := 0) (b := 0) rfl rfl (by decide +kernel) trivial
    intro i j _
    change Exponent.result (if decide (j ≠ 0) = true then Integers.calculate i j .div else .ok j)
      = maybe i j
    by_cases zero : j = 0
    · cases zero
      rfl
    · rw [decide_eq_true zero,ite_eq_left rfl,Integers.calculate,ite_eq_right zero,
        maybe,ite_eq_right zero]
      rfl
  · apply Require.unary (x := "x") (witness := 0) rfl rfl trivial
    intro i _
    rfl

theorem checked : Verified FlowInput.program contracts := FlowIntegerInput.verified goals

end UserProof
