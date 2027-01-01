import FlowClassWithRaw
import FlowClassInspectThen
import FlowClassRemove
import FlowClassLinearFallback

/-! A getter may update an outer counter, delete an own property, or
    allocate a new unscopables map after mutating a captured toggle. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

open Flow.Linear.Gate (allow found after)
open Flow.Linear.Query (Reads)

def bump (scope : Scope) (x : String) : Code Unit :=
  .read fun s => insist (s.lexicalClear scope x) <|
  fetch (s.global x) fun
  | .primitive (.number n) => fetch (CallbackScripts.exactAdd n (.ofNat 1)) fun z =>
    assign x (.primitive (.number z))
  | _ => .blocked "expected a numeric counter"

theorem bump_effect (scope x s) : effect (bump scope x) s = (s.bump scope x).map receipt := by
  rw [bump,effect,World.bump]
  apply allow
  intro _
  apply found
  intro v
  cases v <;> try rfl
  rename_i d
  cases d <;> try rfl
  apply found
  intro z
  exact assign_effect ..

def remove (scope : Scope) (owner x : String) : Code Unit :=
  .read fun s => insist (s.lexicalClear scope owner) <|
  fetch (s.idOf owner) fun i =>
  fetch (s.ordinary i) fun _ =>
  (isolate s.heap (Flow.OrdinaryAccess.remove i (key x))).bind fun
  | (.normal _,heap) => .write {s with heap} (.done ())
  | _ => .blocked "expected an ordinary delete result"

theorem remove_effect (scope owner x s) :
    effect (remove scope owner x) s = (s.remove scope owner x).map receipt := by
  rw [remove,effect,World.remove]
  apply allow
  intro _
  apply found
  intro i
  apply found
  intro _
  apply after (show Reads s _ _ from (Flow.Linear.isolate_eq ..).trans
    (congrArg (Option.map fun r => (r,s))
      (Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.remove_iff ..) _)))
  rintro ⟨out,_⟩
  cases out <;> rfl

def flip (scope : Scope) (field toggle : String) : Code V :=
  .read fun s => insist (s.lexicalClear scope toggle) <|
  fetch (s.global toggle) fun v =>
  let value := flag (!Objects.Properties.truthy v)
  (assign toggle value).bind fun _ =>
  (fresh (ProxyCall.dataObject.put (key field) (.fresh value))).bind fun i => .done (.object i)

theorem flip_effect (scope field toggle s) :
    effect (flip scope field toggle) s = s.flip scope field toggle := by
  rw [flip,effect,World.flip]
  cases s.lexicalClear scope toggle with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl]
    apply Reads.visit
    intro v
    rw [sequence,assign_effect]
    dsimp only
    cases s.assign toggle (flag (!Objects.Properties.truthy v)) <;> rfl

end JsProof.Test262.ProxyWith.ScopeFlow
