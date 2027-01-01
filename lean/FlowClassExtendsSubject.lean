import FlowClassHeritageAccessor
import Test262ClassExtends

/-! Direct functions, wrappers and proxies have separate identities.
    The allocation of a prototype for a generator remains independent
    of whether the function has a Construct method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)

def function (k : ClassDefinition.Kind) : Code ObjectId :=
  if k = .generator ∨ k = .asyncGenerator then
    (make {prototype := some Brand.ordinary.prototype}).bind fun p =>
    make ((ObjectBox.functionObject 0).put (key "prototype")
      (.data (.object p) true false false))
  else make (ObjectBox.functionObject 0)

theorem function_effect (k h) :
    effect (function k) h = some (makeFunction h k) := by
  rw [function,makeFunction]
  by_cases test : k = .generator ∨ k = .asyncGenerator
  · rw [ite_eq_left test,ite_eq_left test]; rfl
  · rw [ite_eq_right test,ite_eq_right test]; rfl

def bindTarget (id : ObjectId) : Code ObjectId :=
  .read fun h =>
  fetch (h.node id) fun o => make {(ObjectBox.functionObject 0) with prototype := o.prototype}

theorem bind_effect (id h) :
    effect (bindTarget id) h = ClassExtends.bindTarget h id := by
  rw [bindTarget,effect,ClassExtends.bindTarget]
  cases h.node id <;> rfl

def ordinary : Code (ObjectId × ObjectId) :=
  (generated .undef).bind fun id =>
  (bindTarget id).bind fun fn => .done (id,fn)

theorem ordinary_effect (h) :
    effect ordinary h = (boundPlain h).map fun r => ((r.1,r.2.1),r.2.2) := by
  rw [ordinary,Flow.Linear.sequence,generated_effect,boundPlain,ClassBuild.BuildFlow.generated_shape h .undef]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [Flow.Linear.sequence,bind_effect]
  cases ClassExtends.bindTarget (ObjectBox.generated h .undef).2 h.nodes.length <;> rfl

def finish (id base : ObjectId) : Code Fn :=
  .read fun h => .done ⟨id,base,h⟩

def subject : Subject → Code Fn
  | .direct kind => (function kind).bind fun id => finish id id
  | .bound kind => (function kind).bind fun id =>
    (bindTarget id).bind fun wrapper => finish wrapper id
  | .proxy kind => (function kind).bind fun id =>
    (make {prototype := some Brand.function.prototype}).bind fun proxy => finish proxy id
  | .boundPlain => ordinary.bind fun pair => finish pair.2 pair.1
  | .builtinProxy => (make (ObjectBox.functionObject 2)).bind fun id => finish id id

theorem subject_effect (sub h) :
    effect (subject sub) h = (Subject.make h sub).map fun fn => (fn,fn.heap) := by
  cases sub with
  | builtinProxy => rfl
  | direct k =>
    rw [subject,Flow.Linear.sequence,function_effect,Subject.make]
    cases makeFunction h k <;> rfl
  | bound k =>
    rw [subject,Flow.Linear.sequence,function_effect,Subject.make]
    cases makeFunction h k with
    | mk id t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [Flow.Linear.sequence,bind_effect]
      cases ClassExtends.bindTarget t id <;> rfl
  | proxy k =>
    rw [subject,Flow.Linear.sequence,function_effect,Subject.make]
    cases makeFunction h k <;> rfl
  | boundPlain =>
    rw [subject,Flow.Linear.sequence,ordinary_effect,Subject.make]
    cases boundPlain h <;> rfl

end JsProof.Test262.ClassExtends.ExtendsFlow
