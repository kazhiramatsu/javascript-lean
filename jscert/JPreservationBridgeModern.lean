import JPreservationBridgeSyntax

/-! Execute the shared syntax with the existing Test262 statement machine.
    Only one loop round and four levels of evaluation are needed. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open JsProof.Test262.Completions.Flow (evaluate sequence_iff Listed)
open JsProof.Test262.Completions (returned)


def Construct.payload : Construct → Option Scalar
  | .choice b a alt => if b then output a else output (alt.getD [])
  | .idle _ => none
  | .stop a => output a
  | .protect a _ => output a
  | .skipped a _ _ _ => output a
  | .caught _ _ h _ => output h

def Construct.modern (p : Construct) := p.payload.getD .undef
def Construct.legacy (p : Construct) (prior : Constant) := p.payload.getD prior.value

def Construct.events : Construct → List Completions.Event
  | .choice b _ _ => [.choose b]
  | .idle _ => [.test false]
  | .stop _ => [.test true]
  | .protect _ _ => [.finallyBlock]
  | .skipped _ _ _ none => []
  | .skipped _ _ _ (some _) => [.finallyBlock]
  | .caught r _ _ none => [.caught r.value]
  | .caught r _ _ (some _) => [.caught r.value,.finallyBlock]

def Construct.after (p : Construct) (s : Completions.State) :=
  {s with log := s.log ++ p.events}

theorem block_list (xs : Arm) (s : Completions.State) :
    Listed (evaluate 1 1) (values xs) s ⟨.normal,output xs⟩ s := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    have one : evaluate 1 1 (.value x.value) s = some (returned x.value,s) := rfl
    have app : Completions.append (returned x.value) ⟨.normal,output xs⟩ =
        ⟨.normal,output (x::xs)⟩ := by
      rw [output]
      cases output xs <;> rfl
    rw [← app]
    exact .step one rfl ih

theorem block_run (xs : Arm) (s : Completions.State) :
    evaluate 1 2 (statements xs) s = some (⟨.normal,output xs⟩,s) :=
  (block_list xs s).replay

theorem break_run (xs : Arm) (s : Completions.State) :
    evaluate 1 2 (.block (values xs ++ [.jump (.stop none)])) s =
      some (⟨.stop none,output xs⟩,s) := by
  have stop : Listed (evaluate 1 1) [.jump (.stop none)] s ⟨.stop none,none⟩ s :=
    .exit rfl (by decide)
  exact (Completions.Flow.appended (block_list xs s) rfl stop).replay

theorem choose_run (b : Bool) (a : Arm) (alt : Option Arm) (s : Completions.State) :
    let p := Construct.choice b a alt
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) := by
  cases b with
  | false =>
    cases alt with
    | none => rfl
    | some y =>
      exact Completions.Flow.branch (test := .literal (.bool false)) (b := false)
        (yes := evaluate 1 2 (statements a)) (no := evaluate 1 2 (statements y))
        (s := s) (t := s) rfl (block_run y _)
  | true =>
    exact Completions.Flow.branch (test := .literal (.bool true)) (b := true)
      (yes := evaluate 1 2 (statements a))
      (no := evaluate 1 2 ((alt.map statements).getD .blank))
      (s := s) (t := s) rfl (block_run a _)

theorem stop_run (a : Arm) (s : Completions.State) :
    let p := Construct.stop a
    evaluate 1 3 p.statement s = some (returned p.modern,p.after s) := by
  let body := Statement.block (values a ++ [.jump (.stop none)])
  let loop : Completions.Flow.Loop := ⟨.literal (.bool true),evaluate 1 2 body,.none,[]⟩
  have final := Completions.Flow.abrupt_test (p := loop) (s := s) (t := s)
    rfl (break_run a (s.emit (.test true))) rfl .undef
  rw [Completions.Flow.stop_unlabeled] at final
  exact Completions.Flow.loop_iff (inner := evaluate 1 2) (setup := .none)
    (test := .literal (.bool true)) (advance := .none) (body := body)
    (rounds := 1) (s := s) |>.mpr ⟨s,1,rfl,.endAt final,Nat.le_refl _⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
