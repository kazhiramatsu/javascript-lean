import JFlowObligations
import Test262Reflexivity

/-!
A contract carried through a logical write. The helper requires a
nonzero argument. Both unreachable calls have a zero actual argument
and target an immutable binding.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.GuardedWrites
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly

def src := "export function safe(x) {\n" ++
  "  x ||= 1n;\n" ++
  "  return divide(x);\n" ++
  "}\n" ++
  "\n" ++
  "export function skipped(x) {\n" ++
  "  const y = 0n;\n" ++
  "  y &&= divide(0n);\n" ++
  "  y ??= divide(0n);\n" ++
  "  return x;\n" ++
  "}\n" ++
  "\n" ++
  "function divide(d) {\n" ++
  "  return 12n / d;\n" ++
  "}\n"

theorem supported : accepts 6 (declarations src) = true := by kernel_rfl
def file := collection supported

def quotient (x : Int) := Int.tdiv 12 x
def safe (x : Int) := if x = 0 then 12 else quotient x

def contracts : Contracts := [
  bigint "safe" (fun _ => True) safe,
  bigint "skipped" (fun _ => True) id,
  bigint "divide" (fun d => d ≠ 0) quotient]

theorem goals : Obligations.All contracts file contracts := by
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · apply Obligations.unary (x := "x") (witness := 0) rfl rfl trivial
    · intro heap x _
      refine ⟨fun _ => trivial,Frames.after_iff.mpr ?_⟩
      intro log hit
      change (if !Flow.truth (big x) then .ok [("x",1)] else .ok [] : Pieces.Outcome) = .ok log at hit
      by_cases eq : x = 0
      · subst x
        cases hit
        exact ⟨⟨trivial,trivial⟩,⟨rfl,1,rfl,by decide +kernel⟩,trivial⟩
      · have yes : Flow.truth (big x) = true := (Comma.truth (big x)).trans (decide_eq_true eq)
        rw [yes,ite_eq_right (by decide)] at hit
        cases hit
        exact ⟨⟨trivial,trivial⟩,⟨rfl,x,rfl,eq⟩,trivial⟩
    · intro x _
      change Exponent.result (Pieces.boundary
        (if !Flow.truth (big x) then .ok [("x",1)] else .ok []) (fun _ => x)
        (fun f => Integers.calculate 12 (f "x") .div)) = .ok (big (safe x))
      by_cases eq : x = 0
      · subst x; rfl
      · have yes : Flow.truth (big x) = true := (Comma.truth (big x)).trans (decide_eq_true eq)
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

theorem checked : ModuleResult src (declarations src) contracts :=
  Obligations.checked supported goals

end JsProof.JSCert.FlowBridge.GuardedWrites
