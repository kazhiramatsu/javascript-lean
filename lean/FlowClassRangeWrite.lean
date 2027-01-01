import FlowClassRangeExpression
import FlowClassRangeCompare

/-! Evaluate each write base, index and new value before the update.
    Later assertions receive the heap produced by the left operand. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RangeScripts.RangeFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects

def compareWith (a b : Expr) (pred : V → V → Bool) : Code Unit :=
  (expression a).bind fun x =>
  (expression b).bind fun y =>
    insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compareWith a b pred) h = (compare h a b pred).map receipt := by
  rw [compareWith,compare]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expression_effect b t)
  intro y _
  dsimp only
  cases pred x y <;> rfl

def matchElements (a b : Expr) : Code Unit :=
  (expression a).bind fun
  | .object i => (expression b).bind fun
    | .object j => checkElements i j budget
    | _ => .blocked "invalid comparison target"
  | _ => .blocked "invalid comparison subject"

theorem match_effect (a b h) :
    effect (matchElements a b) h = (observe h a b).map receipt := by
  rw [matchElements,observe]
  apply Flow.Linear.Gate.value (expression_effect a h)
  intro lhs t
  cases lhs with
  | object i =>
    apply Flow.Linear.Gate.value (expression_effect b t)
    intro rhs u
    cases rhs with
    | object j => exact elements_effect i j budget u
    | _ => rfl
  | _ => rfl

def write (base : Term) (k : Property) (arg : Input) : Code Unit :=
  (HookFlow.term base).bind fun
  | .object i => .read fun t => fetch (k.eval (project t)) fun key =>
      (input arg).bind (HookFlow.update i key)
  | _ => .blocked "invalid assignment target"

theorem write_effect (base k arg h) :
    effect (write base k arg) h = (step h (.write base k arg)).map receipt := by
  rw [write,step]
  apply Flow.Linear.Gate.value (HookFlow.term_effect base h)
  intro v t
  cases v with
  | object i =>
    rw [effect]
    apply found
    intro index
    apply Flow.Linear.Gate.value (input_effect arg t)
    intro x u
    exact HookFlow.update_effect i index x u
  | _ => rfl

def erase (base : Term) (k : Property) : Code Unit :=
  (HookFlow.term base).bind fun
  | .object i => .read fun t => fetch (k.eval (project t)) (HookFlow.erase i)
  | _ => .blocked "invalid delete target"

theorem erase_effect (base k h) :
    effect (erase base k) h = (step h (.remove base k)).map receipt := by
  rw [erase,step]
  apply Flow.Linear.Gate.value (HookFlow.term_effect base h)
  intro v t
  cases v with
  | object i =>
    rw [effect]
    apply found
    intro index
    exact HookFlow.erase_effect i index t
  | _ => rfl

def discard (job : Code V) : Code Unit := job.bind fun _ => .done ()

theorem discard_effect {job : Code V} {h obs} (ran : effect job h = obs) :
    effect (discard job) h = (obs.map Prod.snd).map receipt := by
  rw [discard,sequence,ran]
  cases obs with
  | none => rfl
  | some pair => cases pair; rfl

end JsProof.Test262.RangeScripts.RangeFlow
