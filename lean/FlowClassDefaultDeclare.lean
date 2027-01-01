import FlowClassDefaultConstruct
import FlowClassBoxRead
import FlowLinearIsolate
import Test262ClassDefault

/-! A class binding is published only after the prototype check and
    allocation. Both links are established on the original world. -/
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

abbrev Script := Flow.Linear.Code Machine

def ancestor (base : String) : Script (Class × Layout) :=
  .read fun m =>
  fetch (m.lookup base) fun cls => fetch cls.layout fun layout =>
  (isolate m.heap (ObjectBox.BoxFlow.load cls.id (key "prototype"))).bind fun r =>
  insist (decide (r.1 = .object layout.prototype)) (.done (cls,layout))

theorem ancestor_effect (base m) :
    effect (ancestor base) m = (do
      let superclass ← m.lookup base
      let parent ← superclass.layout
      guard (decide (ObjectBox.read m.heap superclass.id (key "prototype") =
        some (.object parent.prototype)))
      return ((superclass,parent),m)) := by
  rw [ancestor,effect]
  cases m.lookup base with
  | none => rfl
  | some cls =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases cls.layout with
    | none => rfl
    | some layout =>
      dsimp only [Option.bind_some]
      rw [sequence,isolate_eq,ObjectBox.BoxFlow.load_effect]
      cases ObjectBox.read m.heap cls.id (key "prototype") with
      | none => rfl
      | some v =>
        dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
        by_cases eq : v = .object layout.prototype
        · subst v
          rw [decide_eq_true rfl,decide_eq_true rfl]
          rfl
        · rw [decide_eq_false eq,decide_eq_false (fun e => eq (Option.some.inj e))]
          rfl

def publish (name : String) (arity : Nat) (parent : Option Layout)
    (kind : Layout → Class) : Script Unit :=
  .read fun m =>
  (isolate m.heap (create name arity parent)).bind fun pair =>
  .write (m.add name (kind pair.1) pair.2) (.done ())

theorem publish_effect (name arity parent kind m) :
    effect (publish name arity parent kind) m =
      (newClass m.heap name arity parent).map fun r => ((),m.add name (kind r.1) r.2) := by
  rw [publish,effect,sequence,isolate_eq,create_effect]
  cases newClass m.heap name arity parent <;> rfl

def define (name : String) (d : Declaration) : Script Unit :=
  .read fun m => fetch (m.fresh name) fun _ =>
  match d with
  | .base body => publish name body.arity none fun layout => .base layout body
  | .derived base mode => (ancestor base).bind fun r =>
    publish name mode.arity (some r.2) fun layout => .derived layout r.1 mode

theorem define_effect (name d m) :
    effect (define name d) m = (m.define name d).map fun t => ((),t) := by
  rw [define.eq_def,effect,Machine.define.eq_def]
  cases m.fresh name with
  | none => rfl
  | some _ =>
    cases d with
    | base body =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [publish_effect]
      cases newClass m.heap name body.arity none <;> rfl
    | derived base mode =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ancestor_effect]
      cases m.lookup base with
      | none => rfl
      | some cls =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases cls.layout with
        | none => rfl
        | some parent =>
          dsimp only [Option.bind_some]
          cases decide (ObjectBox.read m.heap cls.id (key "prototype") =
            some (.object parent.prototype))
          · rfl
          dsimp only [guard,Option.pure_def]
          rw [ite_eq_left rfl]
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          rw [publish_effect]
          cases newClass m.heap name mode.arity (some parent) <;> rfl

end JsProof.Test262.ClassDefault.DefaultFlow
