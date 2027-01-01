import FlowClassDefaultDeclare
import FlowClassBoxLiteral

/-! Verify Function.prototype.bind by lookup, allocate the bound
    receiver, and preserve the target's internal prototype when
    creating the wrapper. A class descriptor is reified as four fields. -/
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
open ObjectBox (Brand)
open Flow.Linear (isolate isolate_eq)

def builtin (id : ObjectId) (k : Key) (expected : ObjectId) : Code Unit :=
  (ObjectBox.BoxFlow.load id k).bind fun fn =>
  insist (decide (fn = .object expected)) (.done ())

theorem builtin_effect (id k expected h) :
    effect (builtin id k expected) h =
      if decide (ObjectBox.read h id k = some (.object expected)) then some ((),h) else none := by
  rw [builtin,sequence,ObjectBox.BoxFlow.load_effect]
  cases ObjectBox.read h id k with
  | none => rfl
  | some v =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    by_cases eq : v = .object expected
    · subst v
      rw [decide_eq_true rfl,decide_eq_true rfl]
      rfl
    · rw [decide_eq_false eq,decide_eq_false (fun e => eq (Option.some.inj e))]
      rfl

def wrapper (cls : Class) : Code ObjectId :=
  (builtin cls.id (key "bind") bindId).bind fun _ =>
  (SuperMethod.MethodFlow.make {prototype := some Brand.ordinary.prototype}).bind fun _ =>
  .read fun h => fetch (h.node cls.id) fun o =>
    SuperMethod.MethodFlow.make {(ObjectBox.functionObject 0) with prototype := o.prototype}

def bindClass (name target : String) (args : List V) : Script Unit :=
  .read fun m =>
  fetch (m.fresh name) fun _ =>
  fetch (m.lookup target) fun cls =>
  (isolate m.heap (wrapper cls)).bind fun r =>
  .write (m.add name (.bound r.1 cls args) r.2) (.done ())

theorem bind_effect (name target args m) :
    effect (bindClass name target args) m = (m.bind name target args).map fun t => ((),t) := by
  rw [bindClass,effect,Machine.bind]
  cases m.fresh name with
  | none => rfl
  | some _ =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases m.lookup target with
    | none => rfl
    | some cls =>
      dsimp only [Option.bind_some]
      rw [sequence,isolate_eq,wrapper,sequence,builtin_effect]
      cases decide (ObjectBox.read m.heap cls.id (key "bind") = some (.object bindId))
      · rfl
      dsimp only [guard,Option.pure_def]
      rw [ite_eq_left rfl,ite_eq_left rfl]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence]
      dsimp only [SuperMethod.MethodFlow.make,emit,effect,Option.bind_eq_bind,Option.bind_some]
      cases (m.heap.allocate {prototype := some Brand.ordinary.prototype}).2.node cls.id <;> rfl

def describe (layout : Layout) (proto : Bool) : Code V :=
  .read fun h =>
  fetch (h.node (if proto then layout.prototype else layout.ctor)) fun o =>
    match o.own (key (if proto then "constructor" else "prototype")) with
    | some (.data v w e c) =>
      ObjectBox.BoxFlow.record [(key "value",v),(key "writable",flag w),
        (key "enumerable",flag e),(key "configurable",flag c)]
    | _ => .blocked "expected own class data descriptor"

def descriptor (m : Machine) (owner : String) (proto : Bool) : Code V :=
  fetch (m.lookup owner) fun cls => fetch cls.layout fun layout => describe layout proto

theorem descriptor_effect (m owner proto) :
    effect (descriptor m owner proto) m.heap = m.descriptor owner proto := by
  rw [descriptor,Machine.descriptor]
  cases m.lookup owner with
  | none => rfl
  | some cls =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases cls.layout with
    | none => rfl
    | some layout =>
      dsimp only [Option.bind_some]
      rw [describe,effect]
      cases m.heap.node (if proto then layout.prototype else layout.ctor) with
      | none => rfl
      | some o =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases o.own (key (if proto then "constructor" else "prototype")) with
        | none => rfl
        | some d =>
          cases d with
          | data _ _ _ _ => exact ObjectBox.BoxFlow.record_effect ..
          | accessor _ _ _ _ => rfl

end JsProof.Test262.ClassDefault.DefaultFlow
