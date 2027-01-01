import FlowClassToPrimitiveExotic
import FlowClassErrorFrame
import Test262SuperErrorsKey

/-! An exception in a computed key, a null base and a failure of
    ToPropertyKey occur at different points. Each path corresponds to
    the full super property evaluation with the same heap and error. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperErrors.ErrorFlow
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperMethod (Host Name Scope)
open SuperMethod.MethodFlow (Code Answer noCalls no_calls installMethod install_effect
  entry entry_effect layout make)

def index (p : Plan) : Code Answer := Flow.ObjectEffect.lift p.index

def resolve (p : Plan) : Code (Objects.Completion Objects.SuperRef.Pending) :=
  Flow.OrdinarySuper.resolve p.scope.home (.done (.normal (.object p.scope.self))) (index p)

theorem resolve_effect (p) : effect (resolve p) p.heap = p.resolve :=
  effect_of_implements (Flow.OrdinarySuper.resolve_iff p.scope.home
    (Implements.done _) (Flow.ObjectEffect.atomic p.index)) p.heap

def thrown {A : Type} : Objects.Completion A → Code Answer
  | .throwValue e => .done (.throwValue e)
  | _ => .blocked "no thrown value"

def keyExpression (p : Plan) : Code Answer := (index p).bind thrown

theorem index_effect (p) : effect (keyExpression p) p.heap = expression p := by
  unfold keyExpression index expression
  rw [sequence,effect_of_implements (Flow.ObjectEffect.atomic p.index)]
  cases p.index p.heap with
  | none => rfl
  | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

def rejectNull (p : Plan) : Code Answer :=
  (resolve p).bind fun
    | .normal ref => insist (decide (ref.base = .primitive .null)) (.done .typeError)
    | _ => .blocked "missing super reference"

theorem null_effect (p) : effect (rejectNull p) p.heap = nullBase p := by
  unfold rejectNull nullBase
  rw [sequence,resolve_effect]
  cases p.resolve with
  | none => rfl
  | some r =>
    rcases r with ⟨status,h⟩
    cases status with
    | normal ref =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (ref.base = .primitive .null) <;> rfl
    | _ => rfl

def convert (p : Plan) : Code Answer :=
  (resolve p).bind fun
    | .normal ⟨.object _,.object k,_⟩ =>
      (Flow.Coercion.run (Flow.Coercion.methods p.ops) 11 (some .string) (.object k)).bind thrown
    | _ => .blocked "requires a key object"

theorem convert_effect (p) : effect (convert p) p.heap = conversion p := by
  unfold convert conversion
  rw [sequence,resolve_effect]
  cases p.resolve with
  | none => rfl
  | some r =>
    rcases r with ⟨status,h⟩
    cases status with
    | normal ref =>
      rcases ref with ⟨base,k,self⟩
      cases base <;> cases k <;> try rfl
      rename_i id k
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (Flow.Coercion.run_iff
        (Flow.Coercion.models machine p.ops) 11 (some .string) (.object k))]
      cases Objects.Conversion.Exotic.run p.ops 11 h (some .string) (.object k) with
      | none => rfl
      | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl
    | _ => rfl

def reject (p : Plan) : Fault → Code Answer
  | .nullBase _ => rejectNull p
  | .direct | .absent => keyExpression p
  | .conversion => convert p

theorem failure_effect (p fault) :
    effect (reject p fault) p.heap = failure p fault := by
  cases fault with
  | nullBase _ => exact null_effect p
  | direct | absent => exact index_effect p
  | conversion => exact convert_effect p

def evaluate (p : Plan) : Code Answer :=
  Flow.OrdinaryReference.evaluate (CompoundAccess.hooks p.ops) noCalls
    p.scope.home (.done (.normal (.object p.scope.self))) (index p)

theorem evaluated (p) : effect (evaluate p) p.heap = p.evaluate :=
  effect_of_implements (Flow.OrdinaryReference.evaluate_iff p.scope.home
    (ops := CompoundAccess.hooks p.ops) no_calls
    (Implements.done _) (Flow.ObjectEffect.atomic p.index)) p.heap

theorem stage_iff {p fault status t} :
    Flow.Runs machine (reject p fault) p.heap status t ↔ Stage p fault (status,t) := by
  rw [Flow.Linear.runs_iff,failure_effect,failure_iff]

theorem same_access {p fault status t}
    (ran : Flow.Runs machine (reject p fault) p.heap status t) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (evaluate p) p.heap)
      (Flow.VM.start (.done status) t) := by
  rw [Flow.Linear.trace_iff,evaluated]
  exact (stage_iff.mp ran).evaluated

end JsProof.Test262.SuperErrors.ErrorFlow
