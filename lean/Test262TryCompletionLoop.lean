import Test262TryCompletionBody

/-!
TryStatement fills an empty break or continue with undefined before the surrounding statement list sees it. Earlier expression values cannot leak through. A break exits without testing the loop guard. A continue reaches its single false guard. The cost counts the initial body dispatch plus any guard dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCompletion
open GeneratorMeta (V unpack repack)
open JsProof.Values (Datum)

def Script.answer (p : Script) := p.carry.getD Datum.undef
def Script.exit (p : Script) := p.transfer.raw (some (.primitive p.answer))
def Script.finalState (p : Script) : State := ⟨p.body.catches,false⟩
def Script.protectedBody (p : Script) :=
  TryFlow.run .undef (attempt p.body) (some (handler p.rescue)) (some p.cleanup)

theorem filled (p : Script) :
    (p.transfer.raw (p.carry.map Objects.Value.primitive)).fill .undef = p.exit := by
  unfold Script.exit Script.answer
  cases p.carry <;> cases p.transfer <;> rfl

theorem protected_flow (p : Script) :
    TryFlow.Execution .undef (attempt p.body) (some (handler p.rescue))
      (some p.cleanup) {} (p.exit,p.finalState) := by
  have no : (p.transfer.raw (p.carry.map Objects.Value.primitive)).normalExit = false := by
    cases p.transfer <;> rfl
  rw [←filled]
  unfold Script.finalState
  cases kind : p.body with
  | data v =>
    have hit : attempt (.data v) {} = some (.normal (some (.primitive v)),{}) := rfl
    exact TryFlow.abrupt_replaces hit (.bypass rfl) (jumps p {}) no
  | invalidAccess =>
    have hit : attempt .invalidAccess {} = some (.thrown (.object 3),{}) := rfl
    have caught : handler p.rescue (.object 3) {} =
        some (.normal (some (.primitive p.rescue)),⟨true,false⟩) := rfl
    exact TryFlow.abrupt_replaces hit (.caught rfl caught) (jumps p ⟨true,false⟩) no

def Script.block (p : Script) : Action :=
  sequence (TryFlow.value (.primitive p.prior)) (sequence p.protectedBody
    (match p.trailing with | none => TryFlow.empty | some a => dead a))

theorem exits (p : Script) : p.block {} = some (p.exit,p.finalState) := by
  have hit : p.protectedBody {} = some (p.exit,p.finalState) :=
    TryFlow.run_iff.mpr (protected_flow p)
  have no : p.exit.normalExit = false := by unfold Script.exit;cases p.transfer <;> rfl
  unfold Script.block
  rw [sequence]
  refine GeneratorMeta.repack (x := (TryFlow.Result.normal (some (.primitive p.prior)),{})) rfl ?_
  refine GeneratorMeta.repack (abrupt_skips hit no _) ?_
  unfold Script.exit
  cases p.transfer <;> rfl

def Script.loop (p : Script) : TryLoop.Loop State V :=
  ⟨fun _ => some false,p.block,some⟩

def Script.out (p : Script) : TryFlow.Outcome State V :=
  (.normal (some (.primitive p.answer)),p.finalState)

theorem count (p : Script) :
    TryLoop.Trace p.loop p.transfer.confirms false .undef {} p.out := by
  have hit : p.loop.body {} = some (p.exit,p.finalState) := exits p
  unfold Script.exit at hit
  cases k : p.transfer with
  | stop =>
    rw [k] at hit
    exact .done (TryLoop.break_skips rfl hit)
  | next =>
    rw [k] at hit
    exact .more (TryLoop.continue_updates rfl hit rfl) (.done (.stopped rfl))

theorem budget (p : Script) (fuel : Nat) :
    p.loop.run fuel false .undef {} =
      if p.transfer.confirms ≤ fuel then some p.out else none :=
  (count p).exact fuel

def Script.run (p : Script) :=
  sequence (TryFlow.value (.primitive p.lead)) (fun s => p.loop.run 2 false .undef s) {}

theorem result (p : Script) : p.run = some p.out := by
  have enough : p.transfer.confirms ≤ 2 := by cases p.transfer <;> decide
  have hit := budget p 2
  rw [ite_eq_left enough] at hit
  exact repack (x := (TryFlow.Result.normal (some (.primitive p.lead)),{})) rfl (repack hit rfl)

theorem no_leak (p : Script) (empty : p.carry = none) :
    p.run = some (.normal (some .undef),⟨p.body.catches,false⟩) := by
  rw [result,Script.out,Script.answer,empty];rfl

end JsProof.Test262.TryCompletion
