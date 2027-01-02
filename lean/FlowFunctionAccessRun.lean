import FlowFunctionAccessBound

/-!
Run the selected observation from the realm for this exact subject.
No aliasing pattern of the throwing accessors is singled out.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAccessComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Key Heap Calls)
open GeneratorMeta (V key flag num)
open FunctionAccess (Mode Layout Store Field Subject Log Test Query realm property
  receiver invoke readEvent writeEvent outcome)
open AnnexIteration (fire models read_eq)
variable {A B S : Type} {h t u : Store} {k : Field} {a : Layout} {f : Subject}
  {log : Log} {x : V} {p : FunctionAccess.Program} {m : Mode} {strict : Bool}

def run : FunctionAccess.Program → Code Store V
  | .exercise _ k test => (exercise k test).bind fun _ => .done .undef
  | .inspect k q => query k q
  | .newReceiver k n e => (construct k (num n)).bind fun x =>
    insist (Properties.same x (num e)) (.done .undef)
  | .bind => bound.bind fun _ => .done .undef

theorem run_eq (a p) :
    effect (run p) (realm a p.subject) = FunctionAccess.execute a p := by
  cases p with
  | exercise o k test =>
    rw [run,resume,exercise_eq];rfl
  | inspect k q =>
    rw [run,query_eq,FunctionAccess.execute]
    dsimp only [FunctionAccess.Program.subject]
    rw [FunctionAccess.inspect_value];rfl
  | newReceiver k n e =>
    rw [run,sequence,construct_eq,FunctionAccess.execute]
    dsimp only [FunctionAccess.Program.subject]
    rw [FunctionAccess.instance_read]
    dsimp only [Bind.bind,Option.bind]
    cases Properties.same (num n) (num e) <;> rfl
  | bind => rw [run,resume,bound_eq];rfl

theorem run_iff :
    Trace (run p) (realm a p.subject) x t ↔
      FunctionAccess.check p = true ∧ (x,t) = outcome a p := by
  rw [Trace,trace_iff,run_eq,FunctionAccess.exact_iff]

theorem continuation {next : V → Code Store A} {v} :
    Trace ((run p).bind next) (realm a p.subject) v t ↔
      FunctionAccess.check p = true ∧ Trace (next (outcome a p).1) (outcome a p).2 v t := by
  rw [bind_iff]
  constructor
  · rintro ⟨x,u,ran,more⟩
    obtain ⟨ok,eq⟩ := run_iff.mp ran
    rw [←eq]; exact ⟨ok,more⟩
  · rintro ⟨ok,more⟩;exact ⟨_,_,run_iff.mpr ⟨ok,rfl⟩,more⟩

def Observed (strict : Bool) (p : FunctionAccess.Program) :=
  (p.needsStrict = true → strict = true) ∧
    ∀ a, Trace (run p) (realm a p.subject) (outcome a p).1 (outcome a p).2

theorem observed_iff : Observed strict p ↔ FunctionAccess.Observed strict p := by
  refine and_congr Iff.rfl (forall_congr' ?_)
  intro a
  rw [Trace,trace_iff,run_eq]

end JsProof.Test262.FunctionAccessComposition
