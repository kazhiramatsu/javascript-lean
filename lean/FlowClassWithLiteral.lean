import FlowClassWithRaw

/-! Captured getter installation allocates the function, defines the
    property, then records its closure with the current with scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found)

def installGetter (owner : ObjectId) (k : Key) (scope : Scope) (g : Getter)
    (literal : Bool) : Code Unit :=
  .read fun s => fetch (s.ordinary owner) fun o =>
  insist (o.extensible && (o.own k).isNone) <|
  (fresh {}).bind fun id => .read fun t =>
  .write (t.replace owner (o.put k (.accessor (some id) none literal literal))) <|
  .read fun u => .write {u with getters := (id,⟨scope,g⟩)::u.getters} (.done ())

theorem getter_effect (owner k scope g lit s) :
    effect (installGetter owner k scope g lit) s =
      (s.addGetter owner k scope g lit).map receipt := by
  rw [installGetter,effect,World.addGetter]
  apply found
  intro o
  apply allow
  intro _
  rfl

def materialize (scope : Scope) (o : Literal) : Code Object :=
  match o.field with
  | none => .done ProxyCall.dataObject
  | some (x,v) => (raw scope v).bind fun r =>
    .done (ProxyCall.dataObject.put (key x) (.fresh r))

def literal (scope : Scope) (o : Literal) : Code ObjectId :=
  (materialize scope o).bind fun obj => (fresh obj).bind fun i =>
  match o.getter with
  | none => .done i
  | some g => .read fun t => insist (t.lexicalClear scope "Symbol") <|
    (installGetter i unscopables scope g true).bind fun _ => .done i

theorem literal_effect (scope o s) : effect (literal scope o) s = s.literal scope o := by
  rw [literal,sequence,materialize,World.literal]
  have rest (obj : Object) (t : World) :
      effect ((fresh obj).bind fun i => match o.getter with
        | none => .done i
        | some g => .read fun u => insist (u.lexicalClear scope "Symbol") <|
            (installGetter i unscopables scope g true).bind fun _ => .done i) t =
        (let (i,u) := t.fresh obj
         match o.getter with
         | none => some (i,u)
         | some g => do
           guard (u.lexicalClear scope "Symbol")
           return (i,← u.addGetter i unscopables scope g true)) := by
    cases o.getter with
    | none => rfl
    | some g =>
      rw [sequence,fresh_effect]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect]
      cases (t.fresh obj).2.lexicalClear scope "Symbol" with
      | false => rfl
      | true =>
        rw [insist,ite_eq_left rfl,sequence,getter_effect]
        cases (t.fresh obj).2.addGetter (t.fresh obj).1 unscopables scope g true <;> rfl
  cases o.field with
  | none => exact rest _ _
  | some pair =>
    obtain ⟨x,a⟩ := pair
    dsimp only
    rw [sequence,raw_effect]
    cases s.raw scope a with
    | none => rfl
    | some p => exact rest _ _

end JsProof.Test262.ProxyWith.ScopeFlow
