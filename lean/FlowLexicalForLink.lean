import FlowLexicalForConsumer
import Test262LexicalForProgram

/-!
The second for loop receives the actual memory produced by the first.
The only private state is the independent verification counter. A false
assertion exits with the first failing index before copy or increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ClassicForComposition (Execution Models Actions)
open LexicalFor (Local Phase Ref capture push origin flag final pushed)
variable {phase : LexicalFor.Phase} {n k offset : Nat}
open LexicalFor (Expect array pick series reference accepts valid)
open ForOf.Sparse (calls realm receiver)
variable {p : LexicalFor.Program} {s : Local} {e : Expect} {right : Bool}
open ClassicForComposition (execution_iff)
open LexicalFor (finished failure)
variable {w : JumpLet.Frame}
open ClassicForComposition (heads heads_iff)
variable {last : ForOf.Scalar} {r : ClassicFor.Final JumpLet.Frame} {u t : LexicalFor.State}


def handoff (p : LexicalFor.Program) (tests : Nat) :
    Code LexicalFor.State (ClassicForComposition.Head × JumpLet.Frame) :=
  .read fun actual => isolate (origin 0) (heads (consumer p actual) [] tests)

theorem handoff_iff :
    Trace (handoff p k) u (.inl (r.phase,r.exit),r.state) t ↔
    Execution (consumer p u) [] k (origin 0) r ∧ u = t := by
  rw [handoff,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff,
    isolate_trace,heads_iff (r := r)]

def run (p : LexicalFor.Program) (tests : Nat) :
    Code LexicalFor.State (ClassicForComposition.Head × ClassicForComposition.Head × JumpLet.Frame) :=
  (heads (producer p.phase p.n) [] (p.n+1)).bind fun a =>
    (handoff p tests).bind fun b => .done (a,b)

def result (last : ForOf.Scalar) (r : ClassicFor.Final JumpLet.Frame) :
    ClassicForComposition.Head × ClassicForComposition.Head × JumpLet.Frame :=
  (.inl (.test,.normal (some last)),.inl (r.phase,r.exit),r.state)

theorem run_iff :
    Trace (run p k) (LexicalFor.start p.other) (result last r) t ↔
    Execution (producer p.phase p.n) [] (p.n+1) (LexicalFor.start p.other)
      ⟨.test,.normal (some last),t⟩ ∧ Execution (consumer p t) [] k (origin 0) r := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨a,u,first,rest⟩
    obtain ⟨b,m,second,lastStep⟩ := bind_iff.mp rest
    obtain ⟨pair,rfl⟩ := done_iff.mp lastStep
    rw [result,Prod.mk.injEq] at pair
    obtain ⟨rfl,rfl⟩ := pair
    obtain ⟨test,rfl⟩ := (handoff_iff (r := r)).mp second
    exact ⟨heads_iff.mp first,test⟩
  · rintro ⟨first,second⟩
    exact ⟨_,_,heads_iff.mpr first,bind_iff.mpr
      ⟨_,_,handoff_iff.mpr ⟨second,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem actual (ok : Trace (run p k) (LexicalFor.start p.other) (result last r) t) :
    t = producedState p := by
  obtain ⟨_,first⟩ := produced p.phase p.n p.other
  have eq := ClassicForComposition.unique (producer_models _ _) (producer_models _ _)
    (run_iff.mp ok).1 first
  exact congrArg ClassicFor.Final.state eq.2

theorem failed (bounds : valid p = true) (bad : LexicalFor.check p = false) :
    ∃ i last, i < p.n ∧ (∀ j, j < i → Checked p j) ∧ ¬ Checked p i ∧
      Trace (run p (i+1)) (LexicalFor.start p.other) (result last (failure i)) (producedState p) := by
  obtain ⟨i,lt,front,wrong,stopped⟩ := LexicalFor.refuted bounds bad
  obtain ⟨last,first⟩ := produced p.phase p.n p.other
  exact ⟨i,last,lt,fun j h => checked_iff.mpr (front j h),fun h => wrong (checked_iff.mp h),
    run_iff.mpr ⟨first,(execution_iff (consumer_models bounds)).mpr stopped⟩⟩

end JsProof.Test262.LexicalForComposition
