import FlowClassKeySetup

/-! The converter receives the original receiver and the actual hint.
    Conversion can throw, preventing field initialization, or yield a
    captured symbol. The initializer log is a separate array mutation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassFieldKeys.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (World State put)
open SuperMethod.MethodFlow (Code)
open ClassProcess (Site)
open Flow.Linear.Commands (receipt)
open Values (Text)
open ObjectBox.BoxFlow (method method_iff computed computed_iff)
open ClassProcess.ProcessFlow (Parts Matches)

def invoke (fn self : V) (args : List V) : Code (Objects.Completion V) :=
  match fn,self with
  | .object id,.object _ =>
    insist (args.isEmpty || decide (args = [Conversion.Exotic.argument (some .string)])) <|
    (localValue "err").bind fun err =>
    if fn = err then ObjectBox.BoxFlow.raise .harness
    else .read fun h => fetch (ObjectBox.functionResult h id) fun v => .done (.normal v)
  | _,_ => .blocked "invalid key-conversion call"

theorem invoke_effect (fn self args h) :
    effect (invoke fn self args) h = call h fn self args := by
  cases fn with
  | object id =>
    cases self with
    | object i =>
      dsimp only [invoke,call]
      cases args.isEmpty || decide (args = [Conversion.Exotic.argument (some .string)]) with
      | false => rfl
      | true =>
        dsimp only [insist,guard,Option.pure_def,Option.bind_eq_bind,Option.bind_some]
        rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true)]
        dsimp only [Option.bind_some]
        rw [sequence,local_effect]
        cases ObjectBox.lookup h "err" with
        | none => rfl
        | some err =>
          dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
          by_cases same : Objects.Value.object id = err
          · rw [ite_eq_left same,ite_eq_left same]
            exact ObjectBox.BoxFlow.raise_effect _ _
          · rw [ite_eq_right same,ite_eq_right same,effect]
            cases ObjectBox.functionResult h id <;> rfl
    | _ => rfl
  | _ => rfl

def methods : ObjectBox.BoxFlow.MethodsPlan := ⟨method,operations.callable,invoke⟩

theorem models : Flow.Coercion.Models machine methods operations := by
  refine ⟨method_iff,fun _ _ => rfl,?_⟩
  intro fn self args h a t
  rw [Flow.Linear.runs_iff]
  exact Iff.of_eq (congrArg (· = some (a,t)) (invoke_effect fn self args h))

def name : Expression → Code (Objects.Completion V)
  | .key k => (label k).bind fun v => .done (.normal v)
  | _ => .blocked "initializer used as name"

theorem name_effect (e h) : effect (name e) h = names h e := by
  cases e with
  | key k =>
    rw [name,sequence,label_effect,names]
    cases k.read h <;> rfl
  | _ => rfl

def fieldValue : Expression → Code (Objects.Completion V)
  | .natural n => .done (.normal (.primitive (.number (.ofNat n))))
  | .push entry result =>
    (ObjectBox.BoxFlow.push "x" (.primitive (.text entry))).bind fun _ =>
    .done (.normal (.primitive (.text result)))
  | _ => .blocked "key used as initializer"

theorem init_effect (e h id) : effect (fieldValue e) h = init h id e := by
  cases e with
  | push entry result =>
    rw [fieldValue,sequence,ObjectBox.BoxFlow.push_effect,init]
    cases ObjectBox.push h "x" (.primitive (.text entry)) <;> rfl
  | _ => rfl

def parts : Parts Expression := ⟨name,computed methods,fun _ => fieldValue⟩

theorem matches_runner : Matches parts runner := by
  refine ⟨?_,computed_iff models,?_⟩
  · intro e h a t
    rw [Flow.Linear.runs_iff]
    exact Iff.of_eq (congrArg (· = some (a,t)) (name_effect e h))
  · intro id e h a t
    rw [Flow.Linear.runs_iff]
    exact Iff.of_eq (congrArg (· = some (a,t)) (init_effect e h id))

end JsProof.Test262.ClassFieldKeys.KeyFlow
