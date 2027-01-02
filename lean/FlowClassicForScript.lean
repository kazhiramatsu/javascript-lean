import FlowClassicForBranch
import FlowLinearIsolate

/-!
Allocate or evaluate the condition once. Pass the actual operand and
resulting heap to the head machine, and test the final frame in situ.
The outer trace keeps the allocated wrapper while exposing the frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ClassicForComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ClassicFor (Input Store point prototypes proto remember)
open Objects.Properties (truthy)
variable {x : Input} {v : Objects.Value} {h : Store}
open ClassicFor (Final Block before assertion)
variable {p : ClassicFor.Program} {n : Nat} {b : Block}
  {s : ClassicFor.Frame} {r : Final ClassicFor.Frame}


def scriptRun (p : ClassicFor.Program) (n : Nat) : Code Store (Answer × ClassicFor.Frame) :=
  (create p.input).bind fun operand =>
    .read fun heap => isolate (before operand heap) (client p.block n)

def Delivered (p : ClassicFor.Program) (n : Nat) (r : Final ClassicFor.Frame) (h : Store) :=
  Trace (scriptRun p n) prototypes ((r.phase,r.exit),r.state) h

theorem delivered_iff : Delivered p n r h ↔
    ∃ v, Trace (create p.input) prototypes v h ∧
      Execution (branch p.block) [] n (before v h) r ∧ ClassicFor.Returns p.block r.state := by
  rw [Delivered,scriptRun,bind_iff]
  apply exists_congr
  intro v
  have step (u : Store) :
      Trace (.read fun heap => isolate (before v heap) (client p.block n)) u
        ((r.phase,r.exit),r.state) h ↔
      (Execution (branch p.block) [] n (before v u) r ∧ ClassicFor.Returns p.block r.state) ∧
        u = h := by
    rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff,isolate_trace]
    exact and_congr client_iff Iff.rfl
  constructor
  · rintro ⟨u,created,tr⟩
    obtain ⟨finished,rfl⟩ := (step u).mp tr
    exact ⟨created,finished⟩
  · rintro ⟨created,finished⟩
    exact ⟨h,created,(step h).mpr ⟨finished,rfl⟩⟩

theorem shape (run : Delivered p n r h) :
    n = 1 ∧ r.state.heap = h ∧ truthy r.state.operand = p.input.condition := by
  obtain ⟨v,created,front,_⟩ := delivered_iff.mp run
  have truth := (create_iff.mp created).truth
  obtain ⟨count,eq⟩ := ClassicFor.exact_one ((execution_iff (branch_models _)).mp front)
  refine ⟨count,?_⟩
  cases test : truthy v with
  | false =>
    rw [test] at eq
    have : r = ClassicFor.quiet v h := eq
    subst r
    exact ⟨rfl,truth⟩
  | true =>
    rw [test] at eq
    have : r = ClassicFor.hit v h := eq
    subst r
    exact ⟨rfl,truth⟩

end JsProof.Test262.ClassicForComposition
