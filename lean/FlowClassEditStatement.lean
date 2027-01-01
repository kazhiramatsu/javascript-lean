import FlowClassEditSetup
import FlowClassEditEmbed
import FlowCallbackStatements

/-! Callback setup statements retain their original Flow implementation.
    The rest of the commands run in the heap component of that machine. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.EditScripts.EditFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open SearchEffects
open Flow.Callback.Profile.LinearStore (wrap performs)

abbrev Program := CallbackComposition.Program
abbrev driver := CallbackScripts.ops []

def removeAt (name : String) (k : Property) : Code Unit :=
  onNamed name fun i => .read fun h =>
    fetch (k.eval (project h)) (HookFlow.erase i)

def fixed (k : Key) (v : Term) : Code Unit :=
  .read fun h => fetch (h.node ArrayScripts.arrayProto) fun o =>
  insist (o.own k).isNone <|
    HookFlow.install ⟨.builtin .arrayProto,k,.data v,some true⟩

def command : Statement → Program Unit
  | .setup s => CallbackComposition.statement [] s
  | .borrow id m => wrap (borrow id ArrayScripts.arrayProto (key m) (key m) (slot m))
  | .borrowObject m => wrap (copyMethod ArrayScripts.objectProto ArrayScripts.arrayProto
      (key m) (key m) (slot m))
  | .remove id k => wrap (removeAt id k)
  | .fixed k v => wrap (fixed k v)
  | .installTag id => wrap (borrow id ArrayScripts.objectProto
      Conversion.toStringKey tagKey ArrayScripts.objectString)
  | .restrictObject id frozen => wrap (onNamed id fun i => restrict i frozen)
  | .lock id => wrap (onNamed id lock)
  | .bind fresh name e => wrap <| .read fun h =>
      insist (fresh || (SearchEffects.lookup h name).isSome) <|
      (expression e).bind fun v => .read fun t => .write (bindName t name v) (.done ())
  | .same neg a b => wrap (compareWith a b (ArrayScripts.same neg))
  | .strict a b .. => wrap (compareWith a b ArrayScripts.strict)
  | .truth e => wrap <| (expression e).bind fun
    | .primitive (.flag true) => .done ()
    | _ => .blocked "expected true"
  | .skip c => wrap <| (call c).bind fun
    | .normal _ => .done ()
    | _ => .blocked "uncaught exception"
  | .throws reason c => wrap <| (call c).bind fun result =>
      .read fun t => insist (matchesError t reason result) (.done ())

theorem command_exact (s h) :
    Flow.Callback.Profile.Performs driver h (command s) (step h s) := by
  cases s with
  | setup x => exact CallbackComposition.exact_step x
  | borrow | installTag => exact performs (borrow_effect ..)
  | borrowObject => exact performs (copy_effect ..)
  | remove id k =>
    rw [command,step]
    apply performs
    rw [removeAt]
    apply onNamed_effect
    · intro i
      rw [effect]
      apply found
      intro index
      exact HookFlow.erase_effect i index h
    · intro _; rfl
    · intro _; rfl
  | fixed k v =>
    rw [command,step]
    apply performs
    rw [fixed,effect]
    apply found
    intro o
    apply allow
    intro _
    exact HookFlow.install_effect ..
  | restrictObject id flag =>
    rw [command,step]
    exact performs (onNamed_effect (fun i => restrict_effect i flag h)
      (fun _ => rfl) (fun _ => rfl))
  | lock id =>
    rw [command,step]
    exact performs (onNamed_effect (fun i => lock_effect i h) (fun _ => rfl) (fun _ => rfl))
  | bind fresh name e =>
    rw [command,step]
    apply performs
    rw [effect]
    apply allow
    intro _
    apply Flow.Linear.Gate.value (expression_effect e h)
    intros
    rfl
  | same | strict => exact performs (comparison ..)
  | truth e =>
    rw [command,step]
    apply performs
    apply Flow.Linear.Gate.value (expression_effect e h)
    intro v t
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | skip c =>
    rw [command,step]
    apply performs
    apply Flow.Linear.Gate.value (call_effect c h)
    intro result _
    cases result <;> rfl
  | throws reason c =>
    rw [command,step]
    apply performs
    apply Flow.Linear.Gate.value (call_effect c h)
    intro result t
    rw [effect]
    dsimp only
    cases matchesError t reason result <;> rfl

end JsProof.Test262.EditScripts.EditFlow
