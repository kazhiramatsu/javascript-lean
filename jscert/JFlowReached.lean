import JFlowObligations
import Test262Reflexivity

/-!
A precondition on a private helper must hold exactly when that
helper is reached. The same call is skipped after a failing argument.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace JsProof.JSCert.FlowBridge.Reached
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Assembly Require

def src := "export function safe(x) { return x && divide(x); }\n" ++
  "export function early(x) { return first(+x, divide(0n)); }\n" ++
  "function first(a, b) { return a; }\n" ++
  "function divide(d) { return 12n / d; }\n"

theorem supported : accepts 6 (declarations src) = true := by kernel_rfl
def file := collection supported

def quotient (x : Int) : Int := Int.tdiv 12 x

def protectedDivide := bigint "divide" (fun d => d ≠ 0) quotient

def contracts : Contracts := [
  bigint "safe" (fun _ => True) quotient,
  single "early" big (fun _ => True) (fun _ => .error .typeError),
  two "first" (fun _ _ => True) (fun a _ => .ok (big a)),
  protectedDivide]

theorem goals : Obligations.All contracts file contracts := by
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

theorem checked : ModuleResult src (declarations src) contracts :=
  Obligations.checked supported goals

def unguarded := "export function unsafe(x) { return divide(x); }\n" ++
  "function divide(d) { return 12n / d; }\n"

theorem recognized : accepts 3 (declarations unguarded) = true := by kernel_rfl

def expected (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .ok (big (quotient x))

def publicEntry := single "unsafe" big (fun _ => True) expected

/-- Even an exact result specification of the exported function would
miss the forbidden call if only its result were checked. -/
theorem result_only (x : Int) (s : World) (r : Val) :
    Runs (system (declarations unguarded)) (.send (.invoke 1 r [big x])) s (expected x) s := by
  apply Assembly.execution (i := 0) (vs := [big x]) (input := fun _ => x) recognized _ s r []
  change some ([big x],Exponent.result (Integers.calculate 12 x .div)) =
    some ([big x],expected x)
  rw [Integers.calculate,expected]
  split <;> rfl

theorem forbidden (m : Module) :
    ¬ ModuleResult unguarded m [publicEntry,protectedDivide] := by
  intro file
  have bound := file.binding.symm.trans (binding recognized)
  cases Except.ok.inj bound
  let h := (Module.initial (declarations unguarded)).heap
  let gate := (True ∧ True) ∧
    ("divide" = "divide" ∧ protectedDivide.pre h .undef [big 0]) ∧ True
  have reached : gate := Obligations.reached (i := 0) (h := h) (r := .undef)
    (input := fun _ => 0) (args := [big 0]) (extra := []) (c := publicEntry)
    recognized rfl rfl ⟨0,rfl,trivial⟩ file
  obtain ⟨d,same,nonzero⟩ := reached.2.1.2
  cases same
  exact nonzero rfl

end JsProof.JSCert.FlowBridge.Reached
