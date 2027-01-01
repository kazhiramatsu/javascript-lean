import JFlowRequire
import JFlowGenerated

/-!
Check requirements chosen independently of the source compiler. The
three ordinary outputs, a short-circuited quotient and a forced
exception are all stated without reference to the inferred contract.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace JsProof.JSCert.FlowBridge.Claims
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Analyze Generated Require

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

theorem goals : Require.All (program file) file contracts := by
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

theorem verified : ModuleResult src (program file) contracts :=
  Require.checked (Option.some_get supported).symm goals


def changed := "export function maybe(n, d) { return d || n / d; }\n"

theorem changed_supported : (analyze 3 changed).isSome = true := by kernel_rfl

def changedFile := (analyze 3 changed).get changed_supported

theorem present : changedFile ≠ [] := by
  intro empty
  have bound : Analysis changed 3 changedFile := Analyze.sound (Option.some_get changed_supported).symm
  exact bound.nonempty (by rw [empty]; rfl)

def first := changedFile.head present

/-- Changing && to || exposes division by zero. The program is supported
by the compiler but cannot satisfy the same behavioral requirement. -/
theorem mutation (m : Module) :
    ¬ ModuleResult changed m [two "maybe" (fun _ _ => True) maybe] := by
  intro spec
  have member : Module.entryAt changedFile 0 = some first := by kernel_rfl
  let s := Module.initial m
  have post := Require.necessary (Option.some_get changed_supported).symm member
    (c := two "maybe" (fun _ _ => True) maybe) (s := s) (r := .undef)
    (f := fun _ => 0) (more := []) rfl ⟨0,0,rfl,trivial⟩ spec
  have contradiction : (.error .rangeError : Reply) = .ok (big 0) :=
    post.2 0 0 rfl trivial
  cases contradiction

end JsProof.JSCert.FlowBridge.Claims
