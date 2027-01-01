import FlowClassCompound
import FlowClassBoxCoerce
import FlowClassMethodEntry
import Test262SuperKey

/-! Allocate two potential super bases, the home, the method and
    the computed index with its own conversion function. Constructors
    and method IDs come from the current heap, never a fixture table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperKey.KeyFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open CompoundAccess (constant)
open SuperMethod.MethodFlow (Code Answer Dispatcher make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open ObjectBox.BoxFlow (load load_effect)

def base (setter : Bool) (v : V) : Code Base :=
  if setter then
    (make (ObjectBox.functionObject 1)).bind fun fn =>
    (make (ordinary.put (key "p") (.accessor none (some fn) true true))).bind fun id =>
      .done ⟨id,some fn,v⟩
  else
    (make (ordinary.put (key "p") (.fresh v))).bind fun id =>
      .done ⟨id,none,v⟩

theorem base_effect (setter v h) :
    effect (base setter v) h = some (allocate setter v h) := by
  cases setter <;> rfl

def setup (p : Program) : Code Site :=
  (base p.action.setter p.first).bind fun first =>
  (base p.action.setter p.second).bind fun second =>
  (make (ObjectBox.functionObject 0)).bind fun method =>
  let obj : Object := {prototype := some first.id}
  (make (obj.put (key "m") (.fresh (.object method)))).bind fun home =>
  (make (ObjectBox.functionObject 0)).bind fun fn =>
  (make (ordinary.put (key "toString") (.fresh (.object fn)))).bind fun index =>
  .read fun h => .done ⟨first,second,home,method,index,fn,h⟩

theorem setup_effect (p) : effect (setup p) ObjectBox.initial = some (p.make,p.make.heap) := by
  rw [setup,sequence,base_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,base_effect]
  rfl

def enter (s : Site) : Code Unit :=
  (load s.home (key "m")).bind fun actual =>
  insist (decide (actual = .object s.method)) <|
  .read fun h => insist (decide (h.node s.method = some (ObjectBox.functionObject 0))) (.done ())

theorem enter_effect (s) :
    effect (enter s) s.heap = if s.enter then some (receipt s.heap) else none := by
  rw [enter,sequence,load_effect,Site.enter]
  cases ObjectBox.read s.heap s.home (key "m") with
  | none => rfl
  | some v =>
    by_cases same : v = .object s.method
    · cases same
      rw [decide_eq_true (Eq.refl _)]
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [decide_eq_true (Eq.refl _),insist,ite_eq_left (Eq.refl true),effect]
      cases decide (s.heap.node s.method = some (ObjectBox.functionObject 0)) <;> rfl
    · rw [decide_eq_false (show some v ≠ some (.object s.method) from
        fun bad => same (Option.some.inj bad))]
      dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [decide_eq_false same]
      rfl

end JsProof.Test262.SuperKey.KeyFlow
