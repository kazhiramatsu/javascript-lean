import Test262FunctionFinallyReturnControl

/-! An iteration statement with a false test runs exactly one body. Unlabeled break bypasses the test. Unlabeled continue reaches the false test. Both can discard a pending return before a subsequent statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionFinallyReturn
open Objects
open Values (Datum Text)
open GeneratorMeta (unpack repack)
open TryFlow (Action Execution Outcome)

def loop (r : Exit) : TryLoop.Loop Unit Datum := ⟨fun _ => some false,pureAction r,some⟩

def complete (r : Exit) : Exit :=
  match TryLoop.carry .undef r with
  | some x => .normal (some x)
  | none => TryLoop.discharge .undef r

theorem ran (r : Exit) : (loop r).run 2 false .undef () = some (complete r,()) := by
  cases r with
  | stop label slot | next label slot => cases label <;> rfl
  | _ => rfl

theorem iteration (r : Exit) :
    ∃ n, n ≤ 2 ∧ TryLoop.Trace (loop r) n false .undef () (complete r,()) :=
  TryLoop.run_iff.mp (ran r)

theorem bypass (slot) :
    TryLoop.Trace (loop (.stop none slot)) 1 false .undef () (.normal (some (slot.getD .undef)),()) :=
  .done (TryLoop.break_skips rfl rfl)

theorem tested (slot) :
    TryLoop.Trace (loop (.next none slot)) 2 false .undef () (.normal (some (slot.getD .undef)),()) :=
  .more (TryLoop.continue_updates rfl rfl rfl) (.done (.stopped rfl))

theorem nested (x y) :
    finish (.returned x) (complete (finish (.returned y) (.stop none none))) = .returned x ∧
    finish (.returned x) (complete (finish (.returned y) (.next none none))) = .returned x ∧
    finish (.returned x) (leave (finish (.returned y) (.stop (some "L") none))) = .returned x :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.FunctionFinallyReturn
