import Test262ClassFieldKeys
import FlowClassProcess
import FlowClassBoxCoerce

/-! Symbol bindings, method allocation and data-object construction
    preserve the identity of every conversion result and error function. -/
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

def localValue (name : String) : Code V :=
  .read fun h => fetch (ObjectBox.lookup h name) .done

theorem local_effect (name h) :
    effect (localValue name) h = (ObjectBox.lookup h name).map fun v => (v,h) := by
  rw [localValue,effect]
  cases ObjectBox.lookup h name <;> rfl

def label : Label → Code V
  | .text s => .done (.primitive (.text s))
  | .ref name => localValue name

theorem label_effect (k h) :
    effect (label k) h = (k.read h).map fun v => (v,h) := by
  cases k with
  | text => rfl
  | ref => exact local_effect _ _

def property (name : Label) : Code Key :=
  (label name).bind fun
    | .primitive (.text s) => .done (.string s)
    | .symbol id => .done (.symbol id)
    | _ => .blocked "unknown property name"

theorem property_effect (name h) :
    effect (property name) h = (name.resolve h).map fun k => (k,h) := by
  rw [property,sequence,label_effect,Label.resolve]
  cases name.read h with
  | none => rfl
  | some v =>
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl

def create : FunctionBody → Code V
  | .skip => .done .undef
  | .fail => localValue "err"
  | .yieldKey k =>
    (label k).bind fun v =>
    match v with
    | .primitive (.text _) | .symbol _ => ObjectBox.BoxFlow.function v
    | _ => .blocked "expected string or symbol"

theorem create_effect (body h) :
    effect (create body) h = makeFunction h body := by
  cases body with
  | skip => rfl
  | fail =>
    rw [create,local_effect,makeFunction]
    cases ObjectBox.lookup h "err" <;> rfl
  | yieldKey k =>
    rw [create,sequence,label_effect,makeFunction]
    cases k.read h with
    | none => rfl
    | some v =>
      cases v with
      | primitive d => cases d <;> rfl
      | _ => rfl

def exotic : Option FunctionBody → Code (List (Key × V))
  | none => .done []
  | some f => (create f).bind fun v => .done [(.symbol 11,v)]

theorem exotic_effect (f h) :
    effect (exotic f) h = makeExotic h f := by
  cases f with
  | none => rfl
  | some x =>
    rw [exotic,sequence,create_effect,makeExotic]
    cases makeFunction h x <;> rfl

def bindMethods (ms : Methods) (name : String) : Code Unit :=
  (exotic ms.exotic).bind fun ext =>
  (create ms.toString).bind fun showKey =>
  (create ms.valueOf).bind fun value =>
  (ObjectBox.BoxFlow.record (ext ++ [(key "toString",showKey),(key "valueOf",value)])).bind
    fun obj => .read fun z => .write (put z name obj) (.done ())

theorem methods_effect (ms name h) :
    effect (bindMethods ms name) h = (ms.bind h name).map receipt := by
  rw [bindMethods,sequence,exotic_effect,Methods.bind]
  cases makeExotic h ms.exotic with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ext,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,create_effect]
    cases makeFunction t ms.toString with
    | none => rfl
    | some pair =>
      rcases pair with ⟨showKey,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,create_effect]
      cases makeFunction u ms.valueOf with
      | none => rfl
      | some pair =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,ObjectBox.BoxFlow.record_effect]
        rfl

end JsProof.Test262.ClassFieldKeys.KeyFlow
