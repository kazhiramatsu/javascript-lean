import Test262TryFinallyCall
import Test262TryLoopTrace

/-! The unobservable body store is Unit. The caller's caught flag is
modeled separately. No finally outcome can change an earlier return
unless the finally itself has an abrupt completion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

abbrev Exit := TryFlow.Result Datum
abbrev Run := Action Unit Datum

def pureAction (r : Exit) : Run := fun s => some (r,s)

def finish (b f : Exit) := (if f.normalExit then b else f).fill .undef

theorem cleanup (b f : Exit) :
    Execution .undef (pureAction b) none (some (pureAction f)) () (finish b f,()) := by
  apply TryFlow.run_iff.mp
  unfold finish
  cases f <;> rfl

def ignoreError : TryFlow.Handler Unit Datum := fun _ => TryFlow.empty

def swallow (b : Exit) : Exit :=
  match b with
  | .thrown _ => .normal (some .undef)
  | _ => b.fill .undef

theorem caught (b : Exit) :
    Execution .undef (pureAction b) (some ignoreError) none () (swallow b,()) := by
  apply TryFlow.run_iff.mp
  cases b <;> rfl

def leave : Exit → Exit
  | .stop (some "L") slot => .normal slot
  | r => r

theorem leave_own (v) : leave (.stop (some "L") v) = .normal v := rfl

theorem normal_keep (x slot) : finish (.returned x) (.normal slot) = .returned x := rfl

theorem replaces {f : Exit} (x) (bad : f.normalExit = false) :
    finish (.returned x) f = f.fill .undef := by rw [finish,bad];rfl

end JsProof.Test262.FunctionFinallyReturn
