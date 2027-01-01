import FlowClassMethodEntry
import Test262ClassDefaultRealm

/-! A class links its constructor and prototype in both directions.
    They inherit separately. Class creation also installs the own
    name and length descriptors with the model's attributes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassDefault.DefaultFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def allocate (parent : Option Layout) : Code Layout :=
  .read fun h =>
  let id := h.nodes.length
  let ctorParent := (parent.map Layout.ctor).getD ObjectBox.Brand.function.prototype
  let protoParent := (parent.map Layout.prototype).getD ObjectBox.Brand.ordinary.prototype
  let ctor := {(ObjectBox.functionObject 0) with prototype := some ctorParent}
  let base := ctor.put (key "prototype") (.data (.object (id+1)) false false false)
  let proto : Object := {prototype := some protoParent,properties :=
    [(key "constructor",.data (.object id) true false true)]}
  (make base).bind fun fn =>
  (make proto).bind fun owner =>
    .done ⟨fn,owner⟩

theorem allocate_effect (parent h) :
    effect (allocate parent) h = some (declare h parent) := by
  unfold allocate declare
  rw [effect]
  dsimp only
  rw [sequence,make,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,make,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  simp only [effect,Heap.allocate,List.length_append,List.length_cons,List.length_nil]

def create (name : String) (arity : Nat) (parent : Option Layout) : Code Layout :=
  (allocate parent).bind fun cls =>
  .read fun t =>
  fetch (t.node cls.ctor) fun o =>
    let ctor := o.put (key "name") (.data (str name) false false true)
    let result := ctor.put Assign.lengthKey (ObjectBox.lengthDescriptor arity)
    .write (t.setNode cls.ctor result) (.done cls)

theorem create_effect (name arity parent h) :
    effect (create name arity parent) h = newClass h name arity parent := by
  unfold create newClass
  rw [sequence,allocate_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [effect]
  cases (declare h parent).2.node (declare h parent).1.ctor <;> rfl

end JsProof.Test262.ClassDefault.DefaultFlow
