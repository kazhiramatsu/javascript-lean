import FlowTryLoopPath
import FlowIfChoiceConditional
import Test262JumpSum

/-!
The equality check precedes a compound addition. Only normal control
reaches the write, and a continue reaches the counter update with no
sum change. The two bounds guard different arithmetic operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpSumComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open GeneratorMeta (V num strict truth flag)
open Values (Number Text)
open JumpSum (Mode sums skipped triangle output)
abbrev World := JumpSum.State
abbrev Script := JumpSum.Program
variable {s t : World} {mode : Mode} {p : Script} {r : TryFlow.Result V}
  {limit n fuel : Nat}

def action : Mode → Block World V
  | .stopAfter m =>
    IfChoiceComposition.select .undef truth
      (.read fun s => .done (.ok (flag (strict (num s.i) (num (m+1))))))
      (.done (.stop none none)) (.done (.normal none))
  | .skipAll =>
    IfChoiceComposition.select .undef truth (.done (.ok (flag true)))
      (.done (.next none none)) (.done (.normal none))

theorem action_eq (m : Mode) : Implements (action m) (JumpSum.action m) := by
  intro s
  cases m with
  | skipAll => rfl
  | stopAfter m =>
    unfold action JumpSum.action
    apply IfChoiceComposition.select_eq <;> intro u <;> rfl

def add : Block World V :=
  .read fun s =>
    let total := s.sum + s.i
    require (total ≤ 2^53)
      (.write {s with sum := total} (.done (.normal (some (num total)))))

def body (mode : Mode) : Block World V :=
  (action mode).bind fun
    | .normal _ => add
    | e => .done e

theorem body_eq (mode : Mode) : Implements (body mode) (JumpSum.body mode) := by
  intro s
  rw [body,sequence,action_eq,JumpSum.body]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal =>
    dsimp only
    rw [add,effect]
    dsimp only
    unfold Flow.Linear.require
    by_cases h : t.sum+t.i ≤ 2^53
    · rw [ite_eq_left h,ite_eq_left h]; rfl
    · rw [ite_eq_right h,ite_eq_right h]; rfl
  | _ => rfl

def loop (limit : Nat) (mode : Mode) : Actions World V where
  test := .read fun s => .done ((Number.ofNat s.i).le (Number.ofNat limit))
  body := body mode
  update := .read fun s =>
    require (s.i+1 ≤ 2^53) (.write {s with i := s.i+1} (.done ()))

theorem model (limit : Nat) (mode : Mode) :
    Models (loop limit mode) (JumpSum.machine limit mode) := by
  refine ⟨fun _ => rfl,body_eq mode,?_⟩
  intro s
  dsimp only [loop,JumpSum.machine]
  rw [store,effect]
  unfold Flow.Linear.require
  by_cases h : s.i+1 ≤ 2^53
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h];rfl

theorem iteration (path : Trace (action mode) s r t) (bad : r.normalExit = false) :
    Trace (body mode) s r t := by
  refine bind_iff.mpr ⟨_,_,path,?_⟩
  cases r with
  | normal => cases bad
  | _ => exact done_iff.mpr ⟨rfl,rfl⟩

end JsProof.Test262.JumpSumComposition
