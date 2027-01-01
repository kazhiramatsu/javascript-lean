import FlowClassCallBody
import Test262SuperCallsEntry

/-! Create an ordinary function and a derived constructor, observing
    the heap of successful calls. A custom returned object appears
    both as the expression result and as the new this binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def generate : Code V := emit fun h => ObjectBox.generated h .undef

def derivedEntry (args : Arguments) (code : Body) (goal : Option ObjectId := none) :
    Code Entry :=
  .read fun h =>
  let fn := h.nodes.length
  generate.bind fun _ =>
  (layout (some ⟨fn,fn+1⟩)).bind fun child =>
    .read fun t =>
      .done {heap := t,plan := {
        child,parent := fn,target := goal.getD child.ctor,args,body := code}}

theorem derived_effect (args code goal h) :
    effect (derivedEntry args code goal) h =
      some (derived h args code goal,(derived h args code goal).heap) := rfl

def call (p : Plan) : Code ObjectId :=
  (invoke p).bind fun
    | .normal obj => .done obj
    | _ => .blocked "constructor should return"

theorem call_effect (e : Entry) :
    effect (call e.plan) e.heap = e.run := by
  rw [call,sequence,invoke_effect,Entry.run]
  rcases e.plan.run e.heap with ⟨_|⟨_,_⟩|⟨_,_⟩,_⟩ <;> rfl

theorem call_iff {e : Entry} {self t} :
    Flow.Runs machine (call e.plan) e.heap self t ↔ e.Constructed self t := by
  rw [Flow.Linear.runs_iff,call_effect,constructed_iff]

def replacement : Code Entry :=
  (make {prototype := some ObjectBox.Brand.ordinary.prototype}).bind fun obj =>
  save "customThisValue" (.object obj) (derivedEntry (.given []) (.custom obj))

theorem replacement_effect :
    effect replacement SuperErrors.initial = some (custom,custom.heap) := rfl

def observe (what : Observe) : Code Unit :=
  replacement.bind fun e =>
  (call e.plan).bind fun self =>
    .read fun t =>
      fetch (what.read t self) fun seen =>
      insist (decide (ObjectBox.lookup t "customThisValue" = some seen)) (.done ())

theorem observe_effect (what) :
    effect (observe what) SuperErrors.initial = what.test.map (fun t => ((),t)) := by
  rw [observe,sequence,replacement_effect,Observe.test]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,call_effect]
  cases custom.run with
  | none => rfl
  | some r =>
    rcases r with ⟨self,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases what.read t self with
    | none => rfl
    | some seen =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases decide (ObjectBox.lookup t "customThisValue" = some seen) <;> rfl

end JsProof.Test262.SuperCalls.CallFlow
