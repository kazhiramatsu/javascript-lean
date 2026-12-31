import Test262FunctionBuiltinConstructRead

/-! The explicit TypeError check follows from the empty-arguments new
expression independently of how a method would behave if called. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

def accepts : Program → Objects.Completion Unit → Bool
  | .typeError,.typeError => true
  | _,_ => false

def check (p : Program) := accepts p .typeError

def Verified (p : Program) :=
  (∀ n, Raises n ⟨"Function",["prototype"]⟩ functionPrototype) ∧
  (∀ n, Visits globals (fun m => FunctionBuiltinPrototype.Intrinsic m ∧
    Raises n (origin m) m)) ∧
  (∀ r, Fresh r → AllChecks r) ∧
  (∀ n path m now start out stop, Known n path m →
    Constructors.EvaluateNew (catalog n path.root) now (attempt path) start out stop →
    accepts p out = true ∧ stop = start)

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨fun n => raises (prototype_known n),globals_rejected,fun _ => complete,?_⟩
  intro n path m now start out stop _ evaluation
  obtain ⟨answer,noEffect⟩ := evaluation.result
  exact ⟨by rw [answer]; exact ok,noEffect⟩

theorem accepts_iff (p : Program) : check p = true ↔ Verified p := by
  refine ⟨verified,?_⟩
  intro ok
  obtain ⟨known,_,run⟩ := ok.1 false
  exact (ok.2.2.2 false _ _ Number.posZero 0 _ _ known (run _ _)).1

end JsProof.Test262.FunctionBuiltinConstruct
