import JPreservation

/-!
JsNumber operations at the concrete apply interface. Every arithmetic
operator and both unary update operations return exactly the Test262
result, without depending on a second arithmetic implementation.
-/
namespace JsProof.JSCert.ExactArithmetic
open Concrete Typed Typed.Total Typed.Invariant Values Test262.Compound.ArithmeticNumber
open Objects.Compound (Binary)
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000

variable {x y z : Number} {b : Binary}

def tag : Binary → String
  | .add => "JsNumber.add"
  | .sub => "sub"
  | .mul => "mult"
  | .div => "div"
  | .mod => "mod"
  | _ => ""

theorem direct (enabled : Enabled b) (x y : Number) :
    math (tag b) x y = num (evaluate enabled x y) := by
  cases enabled <;> rfl

theorem math_iff (enabled : Enabled b) :
    math (tag b) x y = num z ↔ run x y b = some z := by
  rw [direct enabled,evaluated enabled]
  simp only [num,T.val.injEq,Objects.Value.primitive.injEq,Datum.number.injEq,Option.some.injEq]

theorem applied (enabled : Enabled b) :
    op {} "apply" [atom (tag b),num x,num y] = num z ↔ run x y b = some z := by
  have same : op {} "apply" [atom (tag b),num x,num y] = math (tag b) x y :=
    compute_eq r83 (by simp [num,T.ok,atom]) rfl
  rw [same]
  exact math_iff enabled

theorem increment :
    op {} "apply" [atom "add_one",num x] = num z ↔
      run x (Number.ofNat 1) .add = some z := by
  have same : op {} "apply" [atom "add_one",num x] =
      math "JsNumber.add" x (Number.ofNat 1) :=
    compute_eq r82 (by simp [num,T.ok,atom]) rfl
  rw [same]
  exact math_iff .add

theorem decrement :
    op {} "apply" [atom "sub_one",num x] = num z ↔
      run x (Number.ofNat 1) .sub = some z := by
  have same : op {} "apply" [atom "sub_one",num x] =
      math "sub" x (Number.ofNat 1) :=
    compute_eq r82 (by simp [num,T.ok,atom]) rfl
  rw [same]
  exact math_iff .sub

end JsProof.JSCert.ExactArithmetic
